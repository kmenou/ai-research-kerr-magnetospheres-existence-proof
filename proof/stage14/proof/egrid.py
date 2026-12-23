"""Reference observables using angular Gauss integration and spin interpolation."""
from observable import *
N=2520
rS='1.04'
@lru_cache(None)
def gauss(n):
    return tuple(np.asarray(v,object) for v in zip(*(a.legendre_p_root(n,j,True) for j in range(n))))
def vander(t,n):
    # Arb cos(k acos t) via Chebyshev doubling, not a long interval recurrence.
    return np.array([[v.chebyshev_t(k) for k in range(n)] for v in t],object)
def power(c,P,spin,b,bt):
    r=yr(c,P)
    n=angular_order(r)
    if c.last or c.r>=2**-6:print('integrate',c.r,r.str(6),n,flush=True)
    x,w=gauss(n)
    y=((rd(c.r)+rd(c.l))+(rd(c.r)-rd(c.l))*x)/2
    W=6*rd(c.r-c.l)*(w*y**3)
    p=(y*y)[:,None]
    E=vander(x,c.n+1)
    ref=mul(E,P.transpose(1,0,2).reshape(c.n+1,-1)).reshape(n*4,-1)
    g=np.full(len(spin),a(0))
    for k in range(0,len(g),64):
        Z=mul(ref,bt[:,k:k+64])
        G=Z.reshape(n,4,-1).transpose(1,0,2)
        b0=b[k:k+64]
        F,w,I,h=1+b0*G
        qo=w/(F*(2-p*F))
        qi=h*(1/(I*(2-p*I))-p*(b0/(1+b0)))
        Q0=qo+qi
        g[k:k+64]=(qo/(Q0*Q0)*W[:,None]).sum(axis=0)
    return g
@lru_cache(None)
def cmat(n):
    X=np.array([a.cos_pi_fmpq(Q(k,2*n)) for k in range(4*n)],object)
    u=np.arange(n)
    return X[((2*u[:,None]+1)*u[None,:])%(4*n)]
def analytic(Z):
    G=cmat(N)
    t=G[:,1]
    b=bfun(t)
    B=G[:,:len(Z)]
    Fo,Fi,Q0=(mul(B,Z[:,0,:])).T
    Fo=1+b*Fo
    Fi=1+b*Fi
    e=(1-b)/(1+b)
    k=(Fo-(e+1/e-1)*Fi-b*e/(1+e)*Q0)/8
    # Uniform bound for the polar factor on the spin ellipse
    R=rd(rS)
    assert max((abs(Z[:,0,:])*np.array([R**k for k in range(len(Z))])[:,None]).sum(axis=0))<rd('10')
    return t,b,B.T,k
def interpolate(M,Z):
    t,b,bt,k=analytic(Z)
    g=np.full(N,a(0))
    for i,c in enumerate(M.panels):
        g+=power(c,basis(c,Z),t,b,bt)
    c=mul(cmat(N).T,np.stack([k,g],axis=1))*rd(2)/N
    c[0,:]/=2
    assert all(x.rad()<rd('1e-42') for x in c.flat)
    return c
def derivatives(c,D=76):
    R=rd(rS)
    A=rd(1000000)
    # In the uniform norm a quadrature error <=1e-33. True coefficients
    # of either observable for k>=N are bounded by 2*A/R^k.
    extra=2*(rd('1e-33')+2*A/R**N/(1-1/R))
    C=c
    out=[]
    for d in range(3):
        m=2*d
        rem=2*A*N**m/R**N/(1-(rd(1)+rd(1)/N)**m/R)
        loss=rem+N**(m+1)*extra
        tr=abs(C[D:]).sum(axis=0)
        E=loss+tr
        print('derivatives',d,'spin and quadrature',loss.str(7),'high coeff',*[x.str(7) for x in tr],flush=True)
        out.append((C[:D],E))
        C=cder(C)
    return out
if __name__=='__main__':
    ctx.prec=328
    M,n=start()
    t=perf_counter()
    v=interpolate(M,traces(M))
    _=derivatives(v)
    print('total',perf_counter()-t,flush=True)

