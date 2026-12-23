"""Half-power surfaces on the four charts. Run from the chart proof directory.
The fixed-point proof below uses analytic continuation of the trial on its
single panel covering y=.81. The inputs are the full reference arrays.
"""
import sys,os,json,math
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from egrid import *
from flint import arb_series as Series, arb_poly as Poly
from functools import lru_cache
ctx.prec=364
ctx.cap=68
stage=int(Path.cwd().parent.name[5:])
y0=rd('.81')
# Analytic trial on an enlarged disk. The real root stays inside the panel.
zrad=rd('.007')
R=rd('1.04')
Ns=1664
Ny=64
def err(x):return a(0,abs(x).upper())
def dct(w,m):
    g=cmat(len(w))[:,:m]
    c=mul(g.T,np.array(w,dtype=object).reshape(len(w),-1))*2/len(w)
    c[0]/=2
    return c
class Disk:
    def __init__(self,z,r=0):self.z=z;self.r=r
    def __add__(self,b):
        if isinstance(b,Disk):return Disk(self.z+b.z,self.r+b.r)
        return Disk(self.z+b,self.r)
    __radd__=__add__
    def __neg__(self):return Disk(-self.z,self.r)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if isinstance(b,Disk):
            return Disk(self.z*b.z,abs(self.z)*b.r+abs(b.z)*self.r+self.r*b.r)
        return Disk(self.z*b,self.r*abs(b))
    __rmul__=__mul__
    def inv(self):
        h=abs(self.z);assert h>self.r
        return Disk(1/self.z,self.r/(h*(h-self.r)))
    def __truediv__(self,b):
        if isinstance(b,Disk):return self*b.inv()
        return self*(1/b)
    def __rtruediv__(self,b):return self.inv()*b
    def bound(self):return abs(self.z)+self.r

def taylor(M,Z):
    c=M.panels[30]
    assert c.l==.5 and c.r>=.8125
    U=powers(c.n+1,(2*y0-rd(c.r+c.l))/rd(c.r-c.l),2*zrad/rd(c.r-c.l))
    return np.stack([mul(U,B) for B in basis(c,Z)])
def disks(K):
    # Centers on equal intervals of the real spin coordinate.
    n=128
    t=[a(2*j+1-n)/n for j in range(n)]
    m=K.shape[-1]
    lam=np.array([R**j for j in range(m)],object)
    centers=mul(K[:,0,:],vander(t,m).T)
    loss=(R-1+rd(1)/n)
    radii=abs(K[:,1:,:]).sum(axis=1)@lam+(abs(K[:,0,:])@(lam*np.arange(m)**2))*loss
    print('centered trace radii',*[r.str(6) for r in radii])
    peak=[]
    for j,s in enumerate(t):
        y=Disk(y0,zrad)
        p=y*y
        b0=bfun(s)
        # Real rational fractional-linear map from the chart.
        if stage==3:r,d=rd(71)/200,rd(7)/20
        elif stage==4:r,d=rd(1),rd(1)/4
        elif stage==5:r,d=rd(89)/536,rd(1)/5
        else:r,d=rd(1)/10,rd(2)/5
        if stage==5:
            den=625+53*s
            db=32040*loss/(den*(den-53*loss))
        else:
            den=1+r+(r-1)*d*s
            db=2*r*d*loss/(den*(den-abs(r-1)*d*loss))
        b=Disk(b0,db)
        F,w,I,h=[1+b*Disk(v,e) for v,e in zip(centers[:,j],radii)]
        qo=w/(F*(2-p*F))
        qi=h*(1/(I*(2-p*I))-p*(b/(1+b)))
        Q0=qo+qi
        g=12*y*p*qo/(Q0*Q0)
        peak.append([(g-2).bound(),(p*F).bound(),(p*I).bound(),(w-1).bound(),(h-1).bound()])
    bd=[max(x.upper() for x in z) for z in zip(*peak)]
    print('analytic disk costs',*[x.str(10) for x in bd],flush=True)
    return bd

def base_integral(M,Z):
    # Integrate from zero to the fixed y0. Use the tested Gauss order on
    # each interval, including the terminal subinterval.
    t=cmat(Ns)[:,1]
    b=bfun(t);bt=cmat(Ns)[:,:len(Z)].T
    g=np.full(Ns,a(0))
    for j,c in enumerate(M.panels[:31]):
        P=basis(c,Z)
        if j<30:
            g+=power(c,P,t,b,bt)
            continue
        n=angular_order(yr(c,P))
        x,w=gauss(n)
        h=(y0-rd(c.l))/2
        y=y0+h*(x-1)
        W=12*h*(w*y**3)
        p=(y*y)[:,None]
        x=(2*y-rd(c.l+c.r))/rd(c.r-c.l)
        E=vander(x,c.n+1)
        ref=mul(E,P.transpose(1,0,2).reshape(c.n+1,-1)).reshape(n*4,-1)
        print('terminal subpanel',stage,n,flush=True)
        for k in range(0,Ns,48):
            B=b[k:k+48]
            F,w,I,h=1+B*mul(ref,bt[:,k:k+48]).reshape(n,4,-1).transpose(1,0,2)
            qo=w/(F*(2-p*F))
            qi=h*(1/(I*(2-p*I))-p*(B/(1+B)))
            g[k:k+48]+=(qo/(qo+qi)**2*W[:,None]).sum(axis=0)
    file=Path(__file__).resolve().parents[1]/'calculator/data'/f'power{stage}.json'
    d=json.loads(file.read_text())
    assert d['bits']==128 and d['stage']==stage
    coeff=np.array([a(v)*a(2)**-128 for v in d['arrays'][1]],object)[:,None]
    norm=mul(cmat(Ns)[:,:len(coeff)],coeff).ravel()
    # Sup error of the normalized trial power series in export_power.py
    f=g-norm/2+err(rd('1e-26'))
    assert max(abs(x.rad()) for x in f)<rd('2e-26')
    # Bound the analytic continuation of f(y0) on the smaller spin ellipse.
    D=536; r=rd(rS)
    cv=dct(f,D).ravel()
    A=rd(10000)
    ratio=R/r
    extra=4*A*r**(-Ns)/(1-1/r)
    cost=sum((abs(x)+extra)*R**k for k,x in enumerate(cv))+2*A*ratio**D/(1-ratio)
    print('mass of integral offset',cost.str(14),flush=True)
    return t,b,f,cost

def nodal(K,b,f):
    # On the y disk |g-2|<.51 for g = derivative of the normalized integral.
    # Compose the cleared polynomials as series in (y-y0)/zrad on the unit disk.
    T=cmat(Ns)[:,:K.shape[-1]].T
    K0=mul(K.reshape(-1,K.shape[-1]),T).reshape((4,K.shape[1],Ns))
    Y=Series([y0,zrad],prec=Ny)
    P=Y*Y
    def solve(j):
        F,w,I,h=[1+Series((b[j]*L[:,j]).tolist(),prec=Ny) for L in K0]
        qo=w/(F*(2-P*F));qi=h*(1/(I*(2-P*I))-P*(b[j]/(1+b[j])))
        g=12*Y*P*qo/((qo+qi)**2)
        assert g.prec==Ny
        H=Poly(g.coeffs()).integral()*zrad+f[j]
        x=a(0)
        dH=H.derivative()
        for k in range(5):x=(x-H(x)/dH(x)).mid()
        assert abs(x)<rd('.24') and abs(H(x))<rd('8e-26'),(j,x,H(x))
        # The first omitted term, including the path length, costs <1e-38.
        # At real x the trial derivative in y is >1.49.
        z=x+err(rd('1e-23'))
        y=y0+zrad*z
        p=y*y
        Fo=1+Poly(K0[0,:,j].tolist())(z)*b[j]
        Fi=1+Poly(K0[2,:,j].tolist())(z)*b[j]
        assert rd('.808')<y<rd('.812')
        return p,p*Fo,p*Fi
    values=np.array([solve(j) for j in range(Ns)],object)
    assert max(x.rad() for x in values.flat)<rd('1e-24')
    D=128
    # Beyond Ns the analytic spin tail on the original interval has mass
    # < 2 R^(-Ns)/(1-1/R), using the global analytic bound 1.
    B=2*R**(-Ns)/(1-1/R)
    # Instead of forming a large square matrix, bound the first D coefficients
    # by DCT and sample their residual, using the interpolation inequality.
    W=dct(values,D)
    # Use exact dyadics to define the real polynomial approximants.
    scale=a(2)**120
    G=np.array([a(int((x.mid()*scale+rd('.5')).floor().unique_fmpz()))/scale for x in W.flat],object).reshape(W.shape)
    residual=values-mul(cmat(Ns)[:,:D],G)
    assert B<rd('3e-26')
    r=max(x.abs_upper() for x in residual.flat)
    # The Chebyshev-zero interpolation operator has norm <= Ns by the
    # orthogonality of its basis (even 2 Ns suffices).
    error=2*Ns*r+(1+2*Ns)*B
    print('approximation costs',stage,r.str(10),B.str(10),error.str(10),flush=True)
    return G,error
def compute():
    M,n=start();Z=traces(M)
    K=taylor(M,Z)
    bd=disks(K)
    assert bd[0]<rd('.51') and max(bd[1:3])<1 and max(bd[3:])<rd('.26')
    t,b,f,cost=base_integral(M,Z)
    assert cost<rd('.006')
    return nodal(K,b,f)

def certify_extrema(G):
    # Bound the polynomial and find its extrema. All values in T basis.
    deriv=[G]
    for _ in range(3):deriv.append(cder(deriv[-1]))
    n=1024
    t=[a(2*j+1-n)/n for j in range(n)]
    U=mul(vander(t,len(G)),np.hstack(deriv[:3]))
    L=abs(np.hstack(deriv[1:])).sum(axis=0)
    U+=np.array([err(q/n) for q in L])
    def point(x,k):return mul(vander([x],len(G)),np.hstack([d[:,k:k+1] for d in deriv[:3]]))[0]
    vb=rd('1e-21')
    for k in range(3):
        vals,ds,d2=U[:,k::3].T
        print('interval',stage,k,'max derivs',*[v.str(9) for v in L[k::3]],flush=True)
        print('ranges',*[z.str(10) for row in (vals,ds,d2) for z in (min(x.lower() for x in row),max(x.upper() for x in row))])
        if k==0:assert min(vals)>rd('.653') and max(vals)<rd('.659')
        else:assert min(vals)>rd('.4') and max(vals)<rd('.66')
        kind={6:(1,0,-1),3:(1,-1,-1),4:(0,-1,-1),5:(-1,-1,-1)}[stage][k]
        if kind:
            margin=min((kind*v).lower() for v in ds)
            print('moving sign margin',margin.str(12),flush=True)
            assert margin>rd('1e-7')
            x=a(kind);pb=point(x,k)[0]+err(vb)
        else:
            lo,hi=a(-1),a(1)
            assert point(lo,k)[1]>0>point(hi,k)[1]
            for rep in range(96):
                x=(lo+hi)/2
                v=point(x,k)[1]
                if v>0:lo=x
                elif v<0:hi=x
                else:raise ArithmeticError
            x=(lo+hi)/2
            near=rd('.1')
            assert max(d2)<rd('-.0002')
            C=[]
            for j,u in enumerate(t):
                if abs(u-x)<near:
                    C.append(-d2[j].upper())
                else:
                    assert ds[j]*(x-u)>0
            curvature=min(C)
            assert curvature>rd('.00045')
            assert abs(x)<rd('.89')
            radius=rd('4e-9')
            assert curvature*(radius-(hi-lo))**2/2>2*vb
            def aspin(v):
                b=bfun(v)
                return 2*b.sqrt()/(1+b)
            spin=aspin(x-radius).union(aspin(x+radius))
            if stage==6:assert rd('.4931224768')<spin<rd('.4931224782')
            if stage==4:assert rd('.9193209024')<spin<rd('.9193209029')
            print('spin endpoints',spin.lower().str(20),spin.upper().str(20))
            print('critical bracket',stage,k,'center',x.str(18),'curv',curvature.str(12),'spin',spin.str(16))
            # At the maximum of the polynomial use its derivative bound.
            pb=point(x,k)[0]+err(vb+(hi-lo)*L[k])
        if k==0:
            if stage==4:assert rd('.6582453706806124889')<pb<rd('.6582453706806124891')
            else:assert pb<rd('.658244')
        if k==1:
            angle=(1-pb).acos()*180/a.pi()
            if stage==6:assert rd('69.71661249559192740')<angle<rd('69.71661249559192742')
            else:assert angle<rd('69.69')
        print('maximum enclosure',stage,k,pb.str(22),(pb if k==0 else (1-pb).acos()*180/a.pi()).str(22),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    G,error=compute()
    assert error<rd('7e-22')
    certify_extrema(G)
    dest=Path(__import__('os').environ['OUTPUT'])/f'median{stage}.json'
    dest.write_text(json.dumps(dict(stage=stage,bits=120,rows=[[int((a(2)**120*x).unique_fmpz()) for x in row] for row in G]),separators=(',',':'))+'\n')
    print('Half-power checks passed',stage)
