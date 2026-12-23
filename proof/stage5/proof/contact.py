"""Restriction of the preceding endpoint trial on the split angular grid."""
from source import *
def parameter(b):
    return (625*b-445)/(89-53*b)
def getref(M,n,t):
    return decode(combine(encode([t.chebyshev_t(k) for k in range(n)]),load(M)))
def restrict(f,c):
    assert f.l<=c.l<c.r<=f.r
    m=f.n+1
    z=(rd(c.l)+rd(c.r)-rd(f.l)-rd(f.r))/rd(f.r-f.l)
    h=rd(c.r-c.l)/rd(f.r-f.l)
    P=np.full((m,m),a(0),object)
    P[0,0]=a(1)
    P[0,1]=z;P[1,1]=h
    # Columns are T_j(z+h T_1). The last row is still zero in the
    # previous column whenever cmul is needed.
    for j in range(2,m):
        P[:,j]=2*z*P[:,j-1]+2*h*cmul(P[:,j-1:j])[:,0]-P[:,j-2]
    return P
def compare(M,g,A,h):
    rho=rd(17)/16
    mismatch=np.zeros(9,object)
    assert M.m==A.m and M.s==A.s and len(M.panels)==len(A.panels)+1
    for i,c in enumerate(M.panels):
        f=A.panels[min(i,len(A.panels)-1)]
        same=(f.l==c.l and f.r==c.r)
        if not same:R=restrict(f,c)
        for j,(U,V) in enumerate(zip(parts(M,g,c),parts(A,h,f))):
            if not same:V=mul(R,V)
            assert U.shape[0]==c.n+1 and V.shape[0]==f.n+1
            if len(U)<len(V):U=np.pad(U,((0,len(V)-len(U)),(0,0)),constant_values=a(0))
            U[:len(V)]-=V
            L=(abs(U).sum(axis=0)*np.cumprod([a(1)]+[rho]*(U.shape[1]-1))).sum()
            mismatch[j]=max(a(mismatch[j]),L.abs_upper())
    return mismatch
if __name__=='__main__':
    ctx.prec=492
    M,n=start()
    A,h=restore(str(data/'H625.json'))
    b=rd(A.bf);t=parameter(b)
    assert A.bf=='5/8' and abs(t)<1 and 0 in b-bfun(t)
    print('b,t,a',b.str(18),t.str(18),(2*b.sqrt()/(1+b)).str(18),flush=True)
    e=compare(M,getref(M,n,t),A,h)
    print('overlap',*(q.str(8) for q in e))
    assert all(q<rd('1e-20') for q in e)

