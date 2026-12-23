"""Upper spin range. Uniform angular sign outside the last equatorial strip."""
from critical import *
from flint import arb_poly as Poly
t0=rd(3941)/4096 # dyadic
def ball0(x,y):
    return (x+y)/2+err((y-x)/2)
def panel(c,Z):
    n=len(Z)
    C=powers(c.n+1)
    B=powers(n).T
    return [[Poly(v.tolist()) for v in mul(mul(C,d),B)] for d in basis(c,Z)[::2]]

def trial(c,V,t):
    m=rd(c.r+c.l)/2
    h=rd(c.r-c.l)/2
    H=m/h
    b=bfun(t);bp=db(t)
    A=[]
    for P in V:
        g=Poly([u(t) for u in P]); gt=Poly([u.derivative()(t) for u in P])
        def red(u):
            k=u.derivative()*Poly([1/(2*h*h)])
            d=k[0]/H
            return d,k-Poly([H*d,d])
        A.append((g,gt,*red(g),*red(gt)))
    def value(Y):
        y=m+h*Y;p=y*y
        B=[]
        for j,(g,gt,l,r,lt,rt) in enumerate(A):
            z=g(Y);u=l+r(Y)/(H+Y)
            F=1+b*z;Fp=b*u
            Ft=bp*z+b*gt(Y);Fpt=bp*u+b*(lt+rt(Y)/(H+Y))
            w=F+p*Fp;wt=Ft+p*Fpt
            S=F*(2-p*F);St=2*(1-p*F)*Ft
            N=(F*F+2*Fp)/(2*S)
            Nt=(F*Ft+Fpt-N*St)/S
            d=N;t1=Nt
            if j:d-=b*w/(1+b);t1-=bp*w/(1+b)**2+b*wt/(1+b)
            B.append((d,t1))
        (o,ot),(i,it)=B
        K=1+p*(o+i)
        if not K>0:return None
        val=(o-i)/(2*K)
        vt=((ot-it)/2-p*(ot+it)*val)/K
        return val,vt
    return value

def verify(c,Z,i):
    V=panel(c,Z)
    cnt=[0,0,0]
    right=a(1) if not c.last else (2*(rd(127)/128).sqrt()-rd(c.r+c.l))/rd(c.r-c.l)
    def cover(t,goal,idx):
        f=trial(c,V,t)
        def rec(l,h,m):
            cnt[0]+=1
            v=f(ball0(l,h))
            if v is not None and v[idx]<goal:
                cnt[1+idx]+=1
                return
            assert m>0,(i,t,l,h,v,goal)
            x=(l+h)/2
            rec(l,x,m-1);rec(x,h,m-1)
        rec(a(-1),right,32)
    # W_*(p,t0)/p, then derivative with respect to the spin coordinate.
    cover(t0,rd('-.04') if i<=15 else rd('-.000002'),0)
    for k in range(8):
        cover(t0+(1-t0)*a(2*k+1,1)/16,rd('-.0001'),1)
    print('angular',i,'cells,sign,slope',*cnt,flush=True)

if __name__=='__main__':
    ctx.prec=404
    M,n=start()
    Z=traces(M)
    for i in list(map(int,sys.argv[1:])) or reversed(range(11,32)):
        verify(M.panels[i],Z,i)
    print('upper angular sign checks passed')

