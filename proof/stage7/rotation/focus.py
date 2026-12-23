"""Sufficient bounds for the spin derivative of the power fraction in any horizon cap."""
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

            S=F*(2-p*F)
            Sd=2*(1-p*F)*Fd
            if not S>rd('.5'):return None
            v=1/S
            vd=-Sd/S**2
            if j:
                v-=b*p/(1+b)
                vd-=p*bd/(1+b)**2
            qs.append((w(Y)*v,wd(Y)*v+w(Y)*vd))
        (qo,po),(qh,ph)=qs
        if not (qo>rd('.45') and qh>rd('.45') and w(Y)>rd('.3')):return None
        e=po/qo-2*(po+ph)/(qo+qh)
        g=qo/(qo+qh)**2
        T=(-qi-rd('.0013'))*g/w(Y)
        u=rd('.253');v=rd('.208')/3
        rr=[rd('1.036'),rd('.986'),rd('.915'),rd('1.013')][i-3]
        C=6*(u-v*p)*(u*(1+p)-v*(1+p+p*p))/rr
        return e,g+rd('.208')*p,T/C
    return value

def verify(X,l,r,dep):
    assert dep<19,(l,r)
    counts[0]+=1
    # Predict loose bounds from finitely many points, certify independently below.
    vals=[]
    mid=(l+r)/2
    for c,K in X[:nlate]:
        f=evaluator(c,K,mid)
        for j in range(9):
            vals.append(f(a(j-4)/4))
    lo=min(float(v[0]) for v in vals)
    hi=max(float(v[0]) for v in vals)
    spare=min(float(v[2]) for v in vals)-(hi-lo)-.00091
    if spare<=.00005:raise ArithmeticError(i,mid,lo,hi,spare)
    L=rd(str(lo-.46*spare));H=rd(str(hi+.46*spare))
    assert -1<L<H<1
    target=H-L+rd('.00091')
    for idx,(c,K) in enumerate(X):
        f=evaluator(c,K,hull(l,r))
        def sub(u,v,j):
            counts[1]+=1
            val=f(hull(u,v))
            if val is not None:
                e,h,t=val
                if e>L and e<H and h<rd('.50599') and t>target:
                    counts[2]+=1
                    return True
            if j>=min(dep+2,14):return False
            m=(u+v)/2
            return sub(u,m,j+1) and sub(m,v,j+1)
        if not sub(a(-1),a(1),0):
            if dep>=14: print('splitting at',float(mid),dep,idx,flush=True)
            m=(l+r)/2
            verify(X,l,m,dep+1)
            verify(X,m,r,dep+1)
            return
    print('cell',float(l),float(r),L.str(8),H.str(8),*counts,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    ctx.prec=420
    M,n=start()
    i={789:3,803:4,849:5,771:6}[M.n]
    Z=traces(M)
    X=[]
    for k in reversed(range(len(M.panels))):
        c=M.panels[k]
        sn=4 if c.last or (i==5 and k==30) else 1
        for j in reversed(range(sn)):
            X.append((c,panel(c,Z,a(2*j+1-sn)/sn,a(1)/sn)))
        if k==28:nlate=len(X)
    counts=[0,0,0]
    verify(X,a(-1),a(1),0)
    print('Horizon power share tests passed',i,*counts)
