"""Piecewise angular polynomial, graded radial collocation.
Algebraic fixed centers and error verification are separate.
"""
import numpy as np
import scipy.special as sp, scipy.linalg as la
from numpy.polynomial import chebyshev as cb
from equation import evaluate,loads
from time import perf_counter
import os
from fractions import Fraction
def cheb(n,v):
    V=cb.chebvander(2*v-1,n)
    A=np.eye(n+1)
    return [V,V[:,:-1]@cb.chebder(A,1,scl=2),V[:,:-2]@cb.chebder(A,2,scl=2)]
def nodes(n,al=0,be=0):
    return (1+sp.roots_jacobi(n,be,al)[0])/2
def rbas(m,s,v):
    n=m-2
    V,L,D=cheb(n,v)
    x=v[:,None]/s
    dx=1/s
    if s==16:
        x=x*(1+2*v[:,None]**2)
        dx=(1+6*v[:,None]**2)/s
    B=2*V+x*L
    E=2*V+(3+dx)*x*L+x*x*D
    u=np.zeros((len(v),m));u[:,0]=1
    inner=np.ones_like(u)
    return [u]+[np.pad(t,((0,0),(1,0))) for t in [V,B,E]]+[inner]
def elim(n):
    k=2*n//3
    return [k,k+1,n-1,n]
def basis(n,l,r,el,er):
    V,D,_=cheb(n,np.array([0.,1.]))
    A=np.vstack((V[0],D[0]*el/(r-l),V[1],D[1]*er/(r-l)))
    k=elim(n)
    P=np.zeros((n+1,n+1))
    P[[j for j in range(n+1) if j not in k],2:-2]=np.eye(n-3)
    C=np.zeros_like(A);C[:,[0,1,-2,-1]]=np.eye(4)
    P[k]=la.solve(A[:,k],C-A@P)
    return P
def abas(n,l,r,P,t):
    y=l+t[:,None]*(r-l)
    V,D,E=cheb(n,t);D/=(r-l);E/=(r-l)**2
    return [V@P,(V+y/2*D)@P,((3/y*D+E)/4)@P]
indexes=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(4,0),(4,1),(4,2)]
def args(g,R,A):
    # g angular x radial
    outer=g[:,0]
    inner=g.sum(axis=1)
    e0=[(B@outer)[:,None] for B in A]
    e1=[(B@inner)[:,None] for B in A]
    parts=[g@M.T for M in R[1:4]]
    mid=[A[j]@parts[i-1] for i,j in indexes[3:-3]]
    return e0+mid+e1
def jacobian(b,X,p,u,R,A,condense=False):
    t=1.e-25
    J=np.zeros((p.shape[0],X.shape[1],A[0].shape[1],R[0].shape[1]))
    for k in [2,0,1,9,10,11,3,4,5,6,7,8]:
        i,j=indexes[k]
        z=u.copy()
        z[k]=z[k].astype(complex)+t*1j
        d=evaluate(b,X,p,*z).imag/t
        if condense:
            if k==2:
                ratios=d[:,1:]/d[:,:1]
            if k==3: j0=np.zeros_like(J[:,0])
            if i in (1,2,3):
                j0+=d[:,:1,None]*A[j][:,:,None]*R[i][0,None,None,:]
            if i in (0,4):
                if k==2:d[:,1:]=0.
                else:d[:,1:]-=ratios*d[:,:1]
        if i==0:J[:,:,:,0]+=d[:,:,None]*A[j][:,None,:]
        else:J+=d[:,:,None,None]*A[j][:,None,:,None]*R[i][None,:,None,:]
    if condense:
        # Remove influence of all non-constant radial basis terms from extra row multiplication
        # inner includes column zero, handle these by subtracting a separately stored row.
        # accounted for through the outer-column differences above.
        J[:,1:]-=ratios[:,:,None,None]*j0[:,None,:,:]
    J=J.reshape(p.size*X.size,-1)
    return (J,ratios) if condense else J
class Panel:
    def __init__(self,n,l,r,el,er,first,last):
        self.n=n;self.l=l;self.r=r;self.el=el;self.er=er
        self.P=basis(n,l,r,el,er)
        self.idx=np.array([j for j in range(n+1) if not (first and j==1 or last and j==n-1)])
        self.P=self.P[:,self.idx]
        self.t=nodes(n-1,ax if first else 0,aw if last else 0)
        self.y=l+self.t*(r-l)
        self.A=abas(n,l,r,self.P,self.t)
        self.first=first;self.last=last
    def cols(self):return self.P.shape[1]
ax=float(os.getenv('AY','1.5'));aw=float(os.getenv('AW','0'))
class Method:
    def __init__(self,m,s,degrees,b,al=None,be=None,edges=None):
        self.b=float(b);self.bf=str(b);self.m=m;self.s=s
        self.al=float(os.getenv('AV',str(2*s))) if al is None else al
        self.be=float(os.getenv('BV','1')) if be is None else be
        self.v=nodes(m,self.al,self.be);self.X=self.v[None,:]**s
        if self.s==16:self.X=(3*self.v[None,:]**2/(1+2*self.v[None,:]**2))**8
        self.R=rbas(m,s,self.v)
        self.deg=degrees;J=len(degrees)
        if edges is None:edges=[0.]+[2.**i for i in range(1-J,1)]
        self.edges=edges
        er=[(r-l)/n**2 for n,l,r in zip(degrees,edges,edges[1:])]
        self.panels=[];i=0
        for j,n in enumerate(degrees):
            p=Panel(n,edges[j],edges[j+1],er[j-1] if j else er[j],er[j],j==0,j==J-1)
            p.sl=slice(i,i+p.cols());i+=p.cols()-2
            self.panels.append(p)
        self.n=sum(n-1 for n in degrees);self.N=self.n*m
        assert i+2==self.n
    def values(self,g,panel):
        return args(g[panel.sl],self.R,panel.A)
    def row(self,g,panel,jac=False):
        u=self.values(g,panel)
        p=panel.y[:,None]**2
        f=evaluate(self.b,self.X,p,*u)
        if not jac:return f
        J=jacobian(self.b,self.X,p,u,self.R,panel.A)
        return f,J
    def residual(self,g):return np.vstack([self.row(g,c) for c in self.panels])
    def power(self,g):
        P=0;lo=1;hi=0
        for c in self.panels:
            t,w=sp.roots_legendre(c.n*2)
            t=(t+1)/2;y=c.l+t*(c.r-c.l)
            A=abas(c.n,c.l,c.r,c.P,t)
            G=g[c.sl]
            args0=[M@G[:,0] for M in A]+[M@G.sum(axis=1) for M in A]
            O,O1,L,L1=loads(self.b,y*y,*args0)
            P+=np.pi*2*(c.r-c.l)*self.b*np.dot(y**3*w,O*L)
            lo=min(lo,min(O));hi=max(hi,max(O))
        return P,lo,hi
    def convert(self,g,other):
        # coefficient transfer, double precision, used only for initial guesses
        ret=np.zeros((other.n,other.m))
        k=min(self.m,other.m)
        assert self.s==other.s
        for j,c in enumerate(other.panels):
            n=c.n
            t=(np.cos(np.pi*np.arange(n+1)/n)+1)/2
            y=c.l+(c.r-c.l)*t
            V=np.zeros((n+1,k))
            for a in self.panels:
                mask=(y>=a.l)&(y<=a.r)
                if mask.any():
                    T=cb.chebvander(2*(y[mask]-a.l)/(a.r-a.l)-1,a.n)
                    V[mask]=(T@a.P)@g[a.sl,:k]
            R=cb.chebvander(2*t-1,n)@c.P
            ret[c.sl,:k]=np.linalg.lstsq(R,V,rcond=None)[0]
        return ret
    def check(self,g,over=1.25,printout=False):
        peaks=np.zeros(7)
        v=nodes(int(self.m*over)+3,0,0)
        X=v[None,:]**self.s
        R=rbas(self.m,self.s,v)
        h=(1+self.b)/2
        for c in self.panels:
            t=nodes(int(c.n*over)+2)
            y=c.l+t*(c.r-c.l)
            A=abas(c.n,c.l,c.r,c.P,t)
            u=args(g[c.sl],R,A)
            p=y[:,None]**2
            r,d=evaluate(self.b,X,p,*u,info=True)
            a2=h*h*X*X*d['M']/d['R'].v**2
            gam=a2+self.b*p/16
            E=-self.b*p*X*X*r/(d['w'].v*d['sig'].v)**3
            err=E/gam
            # angular primitive
            co=c.P@g[c.sl]
            data=np.array([abs(r).max(),abs(err).max(),abs(err/np.sqrt(p)).max(),abs(E/a2).max(),abs(co).sum(),abs(co[:,-4:]).sum(),abs(co[-4:]).sum()])
            peaks=np.maximum(data,peaks)
            if printout:print('%9.3g'%c.r,*['%.2e'%d for d in data])
        print('off-grid peaks err:',*['%.2e'%d for d in peaks],flush=True)
    def solve(self,g=None,nit=12,show=True,tol=1e-10):
        from linear import Solver
        if g is None:g=np.zeros((self.n,self.m))
        t0=perf_counter()
        for i in range(nit):
            F=Solver(self,g)
            v=F.apply(F.res)
            g=g-v
            if show:print(i,'res',abs(F.res).max(),'step',abs(v).max(),'time',round(perf_counter()-t0,3),flush=True)
            if abs(v).max()<tol:break
        if show:print('power',self.power(g))
        self.check(g,printout=True)
        return g
if __name__=='__main__':
    import sys
    m,s,J,n=map(int,sys.argv[1:5])
    b=float(sys.argv[5]) if len(sys.argv)>5 else .15875
    M=Method(m,s,[n]*J,b)
    g=M.solve()

