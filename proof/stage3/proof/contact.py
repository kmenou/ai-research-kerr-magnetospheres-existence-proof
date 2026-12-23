"""Contact with the center of the previous finite spin theorem."""
from source import *
def parameter(b):
    x=rd(71)/200
    return (b-x*(1-b))/(b+x*(1-b))*20/7
def getref(M,n,t):
    return decode(combine(encode([t.chebyshev_t(k) for k in range(n)]),load(M)))
def compare(M,g,A,h):
    rho=rd(17)/16
    mismatch=np.zeros(9,object)
    assert M.m==A.m and M.s==A.s and len(M.panels)==len(A.panels)
    for c,f in zip(M.panels,A.panels):
        assert c.l==f.l and c.r==f.r and c.n>=f.n
        for j,(U,V) in enumerate(zip(parts(M,g,c),parts(A,h,f))):
            U[:V.shape[0]]-=V
            L=(abs(U).sum(axis=0)*np.cumprod([a(1)]+[rho]*(U.shape[1]-1))).sum()
            mismatch[j]=max(a(mismatch[j]),L.abs_upper())
    return mismatch
if __name__=='__main__':
    ctx.prec=492
    M,n=start()
    A,h=restore(str(data/'M0.json'))
    b=rd(A.bf)
    t=parameter(b)
    assert abs(t)<1 and 0 in b-bfun(t)
    g=getref(M,n,t)
    print('b,t,a',b.str(18), t.str(18), (2*b.sqrt()/(1+b)).str(18),flush=True)
    e=compare(M,g,A,h)
    print('overlap',*(q.str(6) for q in e))
    assert all(q<rd('5e-48') for q in e)

