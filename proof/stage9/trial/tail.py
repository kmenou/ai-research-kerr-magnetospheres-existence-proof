from model import *
from physical import poly
from flint import arb_poly as AP
def mularg(q,low,r):
    return rd(low+r)*q/2+rd(r-low)*cmul(q)/2
def trow(w,c):
    d=cder(w)/(c.r-c.l)
    lo=c.l
    if lo>0:return d
    # d/y at y=0, analytically. 2d/h=(1+T1)z.
    z=np.full_like(w,a(0))
    for i in range(w.shape[0]-1,0,-1):
        z[i-1]=4*d[i]/c.r-2*z[i]-(0 if i+1==len(w) else z[i+1])
    z[0]=z[0]/2
    assert all(0 in v for v in d[0]-c.r*(z[0]+z[1]/2)/2)
    return z
def coeffs(M,g,c):
    u,w,ui,wi,V,W,B,Vh,Wh=parts(M,g,c)
    tu=trow(w,c); T=trow(W,c); Ti=trow(wi,c)
    Bw=2*W+mularg(cder(W.T),0.,1.).T*2/M.s
    J=B+mularg(cder(B.T),0.,1.).T*2/M.s
    # T rows multiplied by y if c.l>0. Divide in final estimate
    return [u,w,tu,V,W,T,B,Bw,J,ui,wi,Ti]
class Major:
    def __init__(self,f):
        if isinstance(f,AP):self.f=f
        else:self.f=AP([abs(f)])
    def __add__(self,t):
        if not isinstance(t,Major):t=Major(t)
        return Major(self.f+t.f)
    __radd__=__add__
    __sub__=__add__
    __rsub__=__add__
    def __neg__(self):return self
    def __mul__(self,t):
        if not isinstance(t,Major):t=Major(t)
        return Major(self.f*t.f)
    __rmul__=__mul__
    def __pow__(self,n):return Major(self.f**n)
    def __truediv__(self,t):return Major(self.f*(a(1)/t))
def x_major(weight,L=312):
    # X = v^8, v = u/(4-3u) = (4/(4-3u)-1)/3.
    # On shifted Chebyshev polynomials v has positive coefficients
    # 1/3, (4/3)*3^(-k), k>=1. Majorize products by assigned degree.
    # At formal radius 2 the assigned mass of v is 3, so 3^8 for X.
    from math import comb
    t=weight/3
    v=[a(sum(comb(8,i)*3**i*comb(j-i+7,7) for i in range(min(8,j)+1)))*t**j/3**8 for j in range(L)]
    return AP(v),3**8*(weight/2)**L
def totals(M,T,c,rad,weight,pr=False,upper=None):
    # majorize univariate high-degree tails, retaining weight rho^k in v.
    fw=np.cumprod(np.array([a(1)]+[weight]*(M.m),object))
    def pack(v):
        L=abs(v)*fw[None,:v.shape[1]]
        return Major(AP(L.sum(axis=int(not rad)).tolist()))
    inputs=[pack(q) for q in T]
    b=rd(M.bf) if upper is None else upper
    y=Major(AP([rd(c.l+c.r)/2,rd(c.r-c.l)/2]) if not rad else rd(c.r))
    assert weight>1 and weight<=rd("1.0190001")
    if rad:
        data,loss=x_major(weight)
        x=Major(data)
    else:x=Major(rd("1.21"))
    # clear extra factor of y by majorizing T rows divided by lower y
    if c.l:
        for i in [2,5,11]:inputs[i]/=rd(c.l)
    V=poly(b,x,y*y,*inputs)
    tail=np.cumsum(np.abs(np.array(V.f.coeffs(),object)[::-1]))[::-1]
    if rad:
        mass=[Major(t.f(a(1))) for t in inputs]
        lost=poly(b,Major(rd("2.21")),y*y,*mass).f[0]*loss
        assert lost<rd("1e-54")
        tail+=lost
    return tail
def n_tail(P,T):
    return next((i for i,w in enumerate(P) if w<T),len(P))
if __name__=='__main__':
    ctx.prec=300
    M,g=restore('../../tmp2/test/'+sys.argv[1]+'.json')
    rho=rd('1.055')
    for i in list(map(int,sys.argv[2:])) or range(len(M.panels)):
        c=M.panels[i];T=coeffs(M,g,c)
        print(i,c.n,end=' ')
        for r in [1,0]:
            P=totals(M,T,c,r,rho)
            print('rad' if r else 'ang',len(P),'%.1g'%float(P[0]),*[n_tail(P,rd('1e-'+str(n))) for n in [28,36,42,48,52]],end=' ',flush=True)
        print()

