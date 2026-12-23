"""High-precision refinement. No proof uses the quality of the numerical inverse."""
from method import *
from linear import Solver
from flint import arb as a, arb_mat as AM,fmpq as Q,ctx
import json
from pathlib import Path
def mat(x):
    return AM(*x.shape,x.ravel().tolist())
def arr(t):
    return np.array(t.tolist(),dtype=object)
def rd(q):
    if isinstance(q,a):return q
    # Grid endpoints and lengths arriving as machine numbers are exact dyadics.
    # Decimal proof constants are supplied as strings. Preserve the distinction.
    v=Fraction(float(q)) if isinstance(q,(float,np.floating)) else Fraction(str(q))
    return a(Q(str(v)))
def mul(x,y):return arr(mat(x)*mat(y))
def chebP(n,v):
    t=2*v-1
    V=np.empty((len(v),n+1),object)
    D=np.empty_like(V);L=np.empty_like(V)
    V[:,0]=a(1);V[:,1]=t
    D[:,0]=a(0);D[:,1]=a(2)
    L[:,0]=L[:,1]=a(0)
    for k in range(2,n+1):
        V[:,k]=2*t*V[:,k-1]-V[:,k-2]
        D[:,k]=2*t*D[:,k-1]+4*V[:,k-1]-D[:,k-2]
        L[:,k]=2*t*L[:,k-1]+8*D[:,k-1]-L[:,k-2]
    return V,D,L
def angP(c):
    n=c.n;el,er,l,r=[a(x) for x in (c.el,c.er,c.l,c.r)]
    V,D,_=chebP(n,np.array([a(0),a(1)],object))
    A=np.vstack((V[0],D[0]*el/(r-l),V[1],D[1]*er/(r-l)))
    k=elim(n)
    P=np.full((n+1,n+1),a(0),object)
    P[[j for j in range(n+1) if j not in k],2:-2]=np.eye(n-3,dtype=int).astype(object)
    C=np.zeros_like(A);C[:,[0,1,-2,-1]]=np.eye(4,dtype=int).astype(object)
    P[k]=arr(mat(A[:,k]).solve(mat(C)-mat(A)*mat(P)))
    return P[:,c.idx]
af=np.frompyfunc(a,1,1)
mid=np.frompyfunc(a.mid,1,1)
class HP:
    def __init__(self,M,over=0):
        self.M=M;self.b=rd(M.bf)
        v=M.v if not over else nodes(int(M.m*over)+5)
        v=af(v)
        s=M.s
        self.X=(((3*v*v/(1+2*v*v))**8) if s==16 else v**s)[None,:]
        V,D,L=chebP(M.m-2,v)
        x=v[:,None]/s
        dx=a(1)/s
        if s==16:
            x=x*(1+2*v[:,None]**2)
            dx=(1+6*v[:,None]**2)/s
        self.R=[mat(W.T).mid() for W in [V,2*V+x*D,2*V+(3+dx)*x*D+x*x*L]]
        self.z=[]
        for c in M.panels:
            n=c.n
            t=c.t if not over else nodes(int(n*over)+3)
            t=af(t)
            h=a(c.r-c.l)
            y=(a(c.l)+t*h)[:,None]
            P=mat(angP(c))
            V,D,E=chebP(n,t);D=D/h;E=E/h**2
            mats=[(mat(Z)*P).mid() for Z in (V,V+y/2*D,(E+3*D/y)/4)]
            self.z.append((y*y,mats))
    def vals(self,g,c,A):
        m=self.M.m
        p=mat(g[c.sl,:])
        W=[M*p for M in A]
        ang=[arr(M) for M in W]
        V=[mat(t[:,1:]) for t in ang]
        return [q[:,:1] for q in ang]+[arr(V[j]*self.R[i-1]) for i,j in indexes[3:-3]]+[q.sum(axis=1,keepdims=True) for q in ang]
    def sample(self,g):
        return [[np.array(q,float) for q in self.vals(g,c,A)] for c,(p,A) in zip(self.M.panels,self.z)]
    def res(self,g):
        return np.vstack([evaluate(self.b,self.X,p,*self.vals(g,c,A)) for c,(p,A) in zip(self.M.panels,self.z)])
    def check(self,g,details=True):
        peaks=np.zeros(8)
        X=self.X;h=(1+self.b)/2
        moments=np.zeros(6)
        for c,(p,A) in zip(self.M.panels,self.z):
            u=self.vals(g,c,A)
            r,d=evaluate(self.b,X,p,*u,info=True)
            a2=h*h*X*X*d['M']/d['R'].v**2
            gam=a2+self.b*p/16
            E=-self.b*p*X*X*r/(d['w'].v*d['sig'].v)**3
            err=E/gam
            co=np.array(mul(angP(c),g[c.sl]),float)
            sup=lambda u:np.max(np.abs(np.array(u,float)))
            pp=np.array(p,float)
            data=np.array([sup(r),sup(err),sup(np.array(err,float)/np.sqrt(pp)),sup(E/a2),abs(co).sum(),abs(co[:,-4:]).sum(),abs(co[-4:]).sum(),sup(E/a2/p)])
            peaks=np.maximum(data,peaks)
            # approximate energy weight and location
            a2f=np.array(a2,float);zf=a2f/np.array(gam,float)
            Z=np.sqrt(zf)
            wgt=np.sqrt(pp*np.sqrt(a2f))
            rr=np.array(E/a2,float)
            v=np.array([sup(wgt*Z*rr),sup(wgt*rr*Z/np.sqrt(pp)),sup(wgt*rr),sup(rr*Z**2/pp**.125),sup(wgt*rr*Z**2),sup(rr*Z)])
            moments=np.maximum(moments,v)
            if details:print('%9.3g'%c.r,*['%.1e'%e for e in data],'norms',*['%.1e'%e for e in v[:2]],flush=True)
        print('off-grid peaks err:',*['%.2e'%e for e in peaks])
        print('moments:',*['%.2e'%e for e in moments],flush=True)
def refine(M,g,steps=10,show=True,solver=None,target=1e-40,prec=224,off=True):
    ctx.prec=prec
    t0=perf_counter()
    hp=HP(M)
    if g.dtype!=object:g=af(g)
    if not solver:solver=Solver(M,None,sample=hp.sample(g))
    for i in range(steps):
        f=hp.res(g)
        rhs=np.array(f,float)
        v=solver.apply(rhs,prec=True)
        g=mid(g-v)
        v=np.array(v,float)
        if show:print('HP',i,'res %.4g'%abs(rhs).max(),'step %.4g'%abs(v).max(),'time',round(perf_counter()-t0,3),flush=True)
        if abs(v).max()<target:break
    if off:HP(M,1.17).check(g)
    return g
def store(path,M,g,bits=168):
    def num(x):
        y=(a(x).mid()*2**bits+a(1)/2).floor().mid()
        return int(y.unique_fmpz())
    obj=dict(b=M.bf,m=M.m,s=M.s,deg=M.deg,bits=bits,
      edges=[str(Fraction(x)) for x in M.edges],
      scale=[str(Fraction(c.er)) for c in M.panels],
      coeff=[[num(x) for x in r] for r in g])
    Path(path).write_text(json.dumps(obj,separators=(',',':')))
def restore(path):
    dd=json.loads(Path(path).read_text())
    M=Method(dd['m'],dd['s'],dd['deg'],Fraction(dd['b']),edges=[float(Fraction(x)) for x in dd['edges']])
    assert len(M.panels)==len(dd['scale'])
    assert all(Fraction(c.er)==Fraction(x) for c,x in zip(M.panels,dd['scale']))
    assert all(Fraction(x)==Fraction(t) for x,t in zip(dd['edges'],M.edges))
    assert all(a(x)==rd(x) for x in M.edges)
    assert (len(dd['coeff']),len(dd['coeff'][0]))==(M.n,M.m)
    return M,af(np.array(dd['coeff'],object))/2**dd['bits']
if __name__=='__main__':
    import sys
    m,s,J,n=map(int,sys.argv[1:5])
    b=sys.argv[5] if len(sys.argv)>5 else '.158750117242'
    b=Fraction(b)
    M=Method(m,s,[n]*J,b)
    gd=M.solve(nit=4)
    g=refine(M,gd)
    if len(sys.argv)>6:store(sys.argv[6],M,g)

