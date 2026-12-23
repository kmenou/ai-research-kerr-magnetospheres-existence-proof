"""The slope near every possible return to half speed, before PDE transfer."""
from observable import *
from flint import arb_poly as Poly
def hull(l,h):
    return (l+h)/2 + a(0,(h-l)/2)
def panel(c,Z):
    U=powers(c.n+1)
    W=powers(len(Z)).T
    out=[]
    m=rd(c.r+c.l)/2
    h=rd(c.r-c.l)/2
    r=m/h
    for d in basis(c,Z)[::2]:
        B=mul(mul(U,d),W)
        K=(np.arange(1,len(B))[:,None]*B[1:])/(2*h*h)
        k0=K[0]/r
        K[0]=a(0)
        K[1]-=k0
        out.append(([Poly(x.tolist()) for x in B],[Poly(x.tolist()) for x in K],Poly(k0.tolist())))
    return out
def trial(c,V,t):
    m=rd(c.r+c.l)/2
    h=rd(c.r-c.l)/2
    r=m/h
    b=bfun(t)
    A=[]
    for row,G,D in V:
        U=Poly([v(t) for v in row])
        d=D(t)
        g=Poly([v(t) for v in G])
        dg=g.derivative()*Poly([r,1])-g
        A.append((U,d,g,dg))
    def value(l,u):
        Y=hull(l,u)
        y=m+h*Y
        p=y*y
        P=[]
        for j,(U,d,g,dg) in enumerate(A):
            F=1+b*U(Y);Fp=b*(d+g(Y)/(r+Y))
            Fpy=b*dg(Y)/(h*(r+Y)**2)
            Fy=2*y*Fp
            w=F+p*Fp
            wy=2*Fy+p*Fpy
            S=F*(2-p*F)
            Sy=2*(1-p*F)*Fy-2*y*F**2
            H=(F**2+2*Fp)/(2*S)
            Hy=(F*Fy+Fpy-H*Sy)/S
            if j:H-=b*w/(1+b);Hy-=b*wy/(1+b)
            P.append((H,Hy))
        (o,oy),(i,iy)=P
        D=1+p*(o+i)
        v=(o-i)/(2*D)
        vy=((oy-iy)/2-v*(2*y*(o+i)+p*(oy+iy)))/D
        return y,v,vy
    return value

def last(c,V,t):
    m=rd(c.r+c.l)/2
    h=rd(c.r-c.l)/2
    b=bfun(t)
    y=Poly([m,h])
    p=y*y
    W=[]
    for row,_,_ in V:
        F=1+Poly([v(t) for v in row])*b
        w=F+y*F.derivative()*(1/(2*h))
        S=F*(2-p*F)
        W.append((w,S))
    (w,S),(v,T)=W
    o=w*T
    i=v*S*(1-b/(1+b)*p*T)
    P=o-i
    Q=2*(o+i)
    Py=P.derivative()*(1/h)
    Qy=Q.derivative()*(1/h)
    def certify(l,u):
        Y=hull(l,u)
        den=Q(Y)
        if not den>0:return 0
        if abs(P(Y))>rd("1e-9")*den:return 1
        if Py(Y)>rd(".00024")*den and abs(Qy(Y))<1000*den:return 2
        return 0
    return certify
def check(Z,c,M,i):
    V=panel(c,Z)
    mode=1 if M.n==789 else 2 if M.n==803 else 3
    assert M.n in (789,803,849)
    tmin=[rd('.74'),rd('-.8'),a(-1)][mode-1]
    tmax=a(1) if mode!=3 else a(3941)/4096
    counts=[0]*4
    def cases(t0,t1,depth):
        assert depth<32,(i,t0,t1,counts)
        counts[0]+=1
        final=i==31
        f=(last if final else trial)(c,V,hull(t0,t1))
        def verify(lo,hi,k):
            counts[1]+=1
            if final:
                j=f(lo,hi)
                if j:counts[1+j]+=1;return True
                if k<=0:return False
                mid=(lo+hi)/2
                return verify(lo,mid,k-1) and verify(mid,hi,k-1)
            y,g,h=f(lo,hi)
            if mode>1 and i<=23:
                if g<rd('-.001'):counts[2]+=1;return True
            elif mode==1 and i<=23:
                if h>rd('.020'):counts[3]+=1;return True
            else:
                if g>rd('1e-9') or g<rd('-1e-9'):counts[2]+=1;return True
                if h>rd('.00055'):counts[3]+=1;return True
            if k<=0:return False
            mid=(lo+hi)/2
            return verify(lo,mid,k-1) and verify(mid,hi,k-1)
        if not verify(a(-1),a(1),min(22 if final else 15,depth+3)):
            u=(t0+t1)/2
            cases(t0,u,depth+1)
            cases(u,t1,depth+1)
    cases(tmin,tmax,0)
    print('panel',i,'spin,calls,sign,derivative',*counts,flush=True)
if __name__=='__main__':
    ctx.prec=420
    M,n=start()
    Z=traces(M)
    for i in list(map(int,sys.argv[1:])) or reversed(range(11,len(M.panels))):
        check(Z,M.panels[i],M,i)
    print('band slope test passed')

