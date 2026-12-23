"""Relative angular rates of physical loads, and shifts at the two ends.
Run from stage3 through stage6 proof directories after the panel masses exist.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from observable import *
from enclose import modes
from flint import arb_poly as Poly
def hull(l,h):
    return (l+h)/2 + a(0,(h-l)/2)
def panel(c,Z,cen,rho):
    U=powers(c.n+1,cen,rho)
    W=powers(len(Z)).T
    out=[]
    for d in basis(c,Z):
        out.append([Poly(x.tolist()) for x in mul(mul(U,d),W)])
    return out,cen,rho
def evaluator(c,K,t):
    K,cen,rho=K
    end=c.last and cen+rho==1
    m,h=rd(c.l+c.r)/2,rd(c.r-c.l)/2
    m,h=m+cen*h,h*rho
    b=bfun(t)
    if i==3:
        g=rd(71)/200
        bd=2*g*rd('.35')/(1+g+(g-1)*rd('.35')*t)**2
    elif i==4:bd=a(1)/8
    elif i==5:bd=rd(32040)/(625+53*t)**2
    else:bd=rd(200)/(55-18*t)**2
    coeff=[]
    for j,B in enumerate(K):
        v=[x(t) for x in B]
        u=[bd*vj+b*x.derivative()(t) for x,vj in zip(B,v)]
        quot=None
        if end and j%2==0:
            Z=a(0)
            q=[]
            for x in u[:0:-1]:
                Z-=x
                q.append(Z)
            quot=Poly(q[::-1])
        coeff.append((1+Poly(v)*b,Poly(u),quot))
    def value(Y):
        y=m+h*Y
        p=y*y
        qs=[]
        for j in range(2):
            f,fd,quot=coeff[2*j]
            w,wd,_=coeff[2*j+1]
            F,Fd=f(Y),fd(Y)
            qi=quot(Y)/(h*(1+y)) if end else Fd/(1-p)
            if not qi<rd(['-.0019','-.018'][j]):return False
            S=F*(2-p*F)
            Sd=2*(1-p*F)*Fd
            if not S>rd('.5'):return False
            v=1/S
            vd=-Sd/S**2
            if j:
                v-=b*p/(1+b)
                vd-=p*bd/(1+b)**2
            qs.append((w(Y)*v,wd(Y)*v+w(Y)*vd))
        (qo,po),(qh,ph)=qs
        if not (qo>rd('.45') and qh>rd('.45')):return False
        if not (abs(po)<1 and abs(ph)<1):return False
        if not (po*(qh-qo)-2*qo*ph)/(qo+qh)**3>rd('-.032'):return False
        dl=bd/(2*b)-(po+ph)/(qo+qh)
        return dl>rd('.020') and dl+po/qo>rd('.020')
    return value
def verify(c,K,k):
    counts=[0,0,0]
    def spin(lo,hi,depth):
        assert depth<23,(i,k,lo,hi,counts)
        f=evaluator(c,K,hull(lo,hi))
        counts[0]+=1
        def sub(l,h,j):
            counts[1]+=1
            if f(hull(l,h)):
                counts[2]+=1;return True
            if j>=min(depth+2,14):return False
            m=(l+h)/2
            return sub(l,m,j+1) and sub(m,h,j+1)
        if not sub(a(-1),a(1),0):
            m=(lo+hi)/2
            spin(lo,m,depth+1);spin(m,hi,depth+1)
    spin(a(-1),a(1),0)
    print('panel',k,'spins calls passed',*counts,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    ctx.prec=420
    M,n=start()
    i={789:3,803:4,849:5,771:6}[M.n]
    T=modes()[1];R=rd("1.035")
    fp=(T[:,:,21]*np.array([R**k for k in range(len(T))])[:,None]).sum(axis=0).max()
    print('stage',i,'spin-weighted Fp mass before b',fp.str(8),flush=True)
    assert fp<10
    Z=traces(M)
    for k,c in enumerate(M.panels):
        order=angular_order(yr(c,basis(c,Z)))
        assert order<=[32,32,32,32,48,80,160,320,1200,1200][max(0,k-22)]
        print('power order',k,order)
    for k in list(map(int,sys.argv[1:])) or reversed(range(len(M.panels))):
        c=M.panels[k]
        sn=4 if i==4 and c.last else 1
        for j in range(sn):
            verify(c,panel(c,Z,a(2*j+1-sn)/sn,a(1)/sn),k)
    print('Passed tests of collimation and load derivatives',i)

