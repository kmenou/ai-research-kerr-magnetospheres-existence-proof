"""Rigorous hemisphere integral and polar coefficient for the reference."""
from source import *
lib.extract.restype=None
def traces(M,lo=0,hi=None):
    n=meta()['n']
    if hi is None:hi=n
    G=load(M,lo,hi)
    Y=np.empty((len(G),M.n,3),ball)
    lib.extract(len(G)*M.n,M.m,addr(G),addr(Y))
    return decode(Y)
def basis(c,z):
    P=angP(c)
    D=cder(P)
    W=P+(2*rd(c.l)/rd(c.r-c.l)+1)*D/2+cmul(D)/2
    v=z[:,c.sl,:2].transpose(1,2,0).reshape(c.cols(),-1)
    q=mul(np.vstack([P,W]),v)
    return q.reshape(2,c.n+1,2,len(z)).transpose(2,0,1,3).reshape(4,c.n+1,len(z))
def variation(c,P,rx):
    # Difference from a real argument by moving radially in the
    # Joukowski variable on the angular ellipse of parameter rx.
    T=abs(P).sum(axis=2)
    h=np.array([(rx**k-rx**-k)/2 for k in range(c.n+1)],object)
    f=rd('.943')*(T*h[None,:]).sum(axis=1)
    y=rd(c.r-c.l)*h[1]/2
    return y,f
def safeangle(c,P,r):
    dy,f=variation(c,P,r)
    # Allow variations of y and the four endpoints with D bounded below.
    return (dy<rd('.013') and all(x<rd('.013') for x in f))
radii_y=['1.001','1.002','1.003','1.005','1.007','1.009','1.012','1.015','1.02','1.03','1.04','1.05','1.06','1.08','1.1','1.125','1.15','1.2','1.25','1.35','1.5','1.75','2','2.5','3','4','5','6','8']
def yr(c,P):
    for r in map(rd,reversed(radii_y)):
        if safeangle(c,P,r):return r
    raise ArithmeticError(variation(c,P,rd(radii_y[0])))
def angular_order(r):
    # for the degree 2m-1 Gauss integration, uniform quadrature error
    for n in range(16,55000,4):
        if 4*rd(1000000)*r**(-2*n)/(1-1/r)<rd('1e-33'):return n
    raise ValueError()
def survey_y(M,Z):
    for i,c in enumerate(M.panels):
        P=basis(c,Z)
        r=yr(c,P)
        n=angular_order(r)
        y,f=variation(c,P,r)
        print(i,r.str(4),n,float(y),*[float(x) for x in f],flush=True)
if __name__=='__main__':
    ctx.prec=248
    M,n=start()
    t=perf_counter()
    Z=traces(M)
    print('loaded',Z.shape,perf_counter()-t,flush=True)
    survey_y(M,Z)

