"""Real interval test of the normalized power ceiling on A."""
from source import *
from observable import traces,basis
def grid(n):
    return np.array([a(2*j+1-n)/n for j in range(n)],object)
def check(Y,T):
    M,n=start()
    assert chart=='A'
    f=traces(M)
    s=grid(T)
    th=chebP(n-1,(s+1)/2)[0]
    b=np.array([bfun(w+a(0,1/T)) for w in s])
    y=grid(Y)
    assert Y==2**int(np.log2(Y)) and T==2**int(np.log2(T))
    mn=a(1)
    for i,c in enumerate(M.panels):
        G=basis(c,f)[2:]
        Q=chebP(c.n,(y+1)/2)[0]
        H=np.array([[a(j*j)/Y+a(k*k)/T for k in range(n)] for j in range(c.n+1)])
        p=((rd(c.r+c.l)+rd(c.r-c.l)*(y+a(0,1/Y)))/2)[:,None]**2
        def row(z):
            d=(H*abs(z)).sum()
            return 1+mul(mul(Q,z),th.T)+a(0,d.upper())
        F,w=map(row,G)
        R=w*(1+b*(1-p*F)**2)*(2-p)/((1+b)*F*(2-p*F))
        v=min(z.lower() for z in R.flat)
        print(i,v.str(10),flush=True)
        mn=min(mn,v)
    print('lower',mn.str(13))
    assert mn>rd('.956')
if __name__=='__main__':
    ctx.prec=256
    check(*map(int,sys.argv[1:]))
