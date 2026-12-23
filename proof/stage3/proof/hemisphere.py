"""Rigorous angular comparison with half speed across the hemisphere."""
from observable import *
from flint import arb_poly as Poly
from functools import lru_cache
spinmax='0.77046894078'
def radius(l,r):
    return a((l+r)/2,(r-l)/2)
@lru_cache(None)
def C(n):
    return powers(n)
def panel(c,Z):
    # P(a,Y,t) with Y and t both ordinary powers.
    mid0=rd(c.r+c.l)/2
    h=rd(c.r-c.l)/2
    n=len(Z)
    Q=basis(c,Z)[::2]
    F=[]
    for d in Q:
        U=mul(mul(C(c.n+1),d),C(n).T)
        K=(np.arange(1,len(U))[:,None]*U[1:])/(2*h*h)
        u=K[0]/3
        K[0]=a(0)
        K[1]-=u
        F.append(([Poly(x.tolist()) for x in U],Poly(u.tolist()),[Poly(x.tolist()) for x in K]))
    return mid0,h,F
def enclosure(v,t):
    m,h,F=v
    b=bfun(t)
    rows=[(Poly([x(t) for x in U]),D(t),Poly([x(t) for x in K])) for U,D,K in F]
    def f(Y):
        y=m+h*Y
        p=y*y
        V=[]
        for i,(P,D,K) in enumerate(rows):
            g=1+b*P(Y);g1=b*(D+K(Y)/(3+Y))
            w=g+p*g1
            S=g*(2-p*g)
            d=(g*g+2*g1)/(2*S)-(b*w/(1+b) if i else 0)
            V.append((d,g))
        G=(V[0][0]-V[1][0])/(2*(1+p*(V[0][0]+V[1][0])))
        return G,y,V[0][0],V[0][1]
    return f
def certify(v,i):
    attempts=[0,0,0]
    def tparts(l,r,depth=0):
        assert depth<48,(i,l,r,attempts)
        attempts[0]+=1
        f=enclosure(v,radius(l,r))
        def check(Y):
            attempts[1]+=1
            G,y,d,g=f(Y)
            if i<=21 and not(rd('.21')<d<rd('.26') and rd('.9001')<g<rd('1.0199')):return False
            return G>rd('.009')*y
        def yparts(left,right,iy=0):
            if check(radius(left,right)):
                attempts[2]+=1
                return True
            if iy>14:return False
            mid=(left+right)/2
            if not check(mid):return False
            return yparts(left,mid,iy+1) and yparts(mid,right,iy+1)
        if not yparts(a(-1),a(1)):
            mid=(l+r)/2
            tparts(l,mid,depth+1);tparts(mid,r,depth+1)
    tparts(a(-1),rd(spinmax))
    return attempts
def outer(v,i):
    attempts=[0,0]
    def partsY(f,l,r,k=0):
        assert k<20
        attempts[1]+=1
        G,y,d,g=f(radius(l,r))
        if rd('.21')<d<rd('.26') and rd('.9001')<g<rd('1.0199'):return
        m=(l+r)/2
        partsY(f,l,m,k+1);partsY(f,m,r,k+1)
    # Include panel 21 and therefore more than y=1e-3.
    for j in range(128):
        attempts[0]+=1
        partsY(enclosure(v,a(-1)+(a(2*j+1,1)/128)),a(-1),a(1))
    return attempts
if __name__=='__main__':
    ctx.prec=408
    M,n=start()
    Z=traces(M)
    for i in list(map(int,sys.argv[1:])) or range(11,31):
        v=panel(M.panels[i],Z)
        print(i,certify(v,i),outer(v,i) if i<=21 else '',flush=True)
    # outer F at lower labels via |F_p| bound in the manuscript
    print('hemisphere tests passed')

