"""Restriction of the preceding endpoint trial on the split angular grid."""
from source import *
import source as src
from types import SimpleNamespace
def parameter(b):
    return (60*b-55)/(11-10*b)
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
def other(b):
    directory=src.data
    src.data=Path(os.getenv('OLD','../../stage10/data'))
    try:
        h=meta()
        assert Fr(h['gamma'])==Fr(21,4) and Fr(h['scale'])==Fr(3,16) and h['m']==288
        assert 0<h['n']<=122 and h['bits']%8==0 and 0<h['bits']<=256
        with open(src.data/'reference.dat','rb') as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==h['sha256']
        M=Method(h['m'],8,h['deg'],Fr(21,25),edges=[0.]+[2.**i for i in range(-30,0)]+[.6875,.875,1.])
        assert M.n==873 and len(M.panels)==len(h['chunks'])==33
        t=(400*b-336)/(63-51*b)
        assert abs(t)<1
        print('earlier',h['sha256'],t.str(13),flush=True)
        return M,getref(M,h['n'],t)
    finally:src.data=directory
def compare(M,g,A,h):
    import verify
    rho=rd('1.025')
    edges=sorted(set(M.edges)|set(A.edges))
    assert M.s==A.s==8 and len(edges)==34
    peak=[a(0)]*7
    for l,r in zip(edges,edges[1:]):
        c=SimpleNamespace(l=l,r=r)
        def rows(N,u):
            f=next(f for f in N.panels if f.l<=l<r<=f.r)
            v=parts(N,u,f)[:7]
            if (f.l,f.r)!=(l,r):
                R=restrict(f,c)
                v=tuple(mul(R,x) for x in v)
            return v
        for j,(Q,H) in enumerate(zip(rows(M,g),rows(A,h))):
            m,n=np.maximum(Q.shape,H.shape)
            v=np.full((m,n),a(0))
            v[:len(Q),:Q.shape[1]]+=Q
            v[:len(H),:H.shape[1]]-=H
            for k in range(0 if j<4 else (8 if j==6 else 16)):
                v=verify.vtimes(v)
            L=(abs(v).sum(axis=0)*np.cumprod([a(1)]+[rho]*(v.shape[1]-1))).sum()
            peak[j]=max(peak[j],L.upper())
        print('through',r,*(q.str(6) for q in peak),flush=True)
    return peak
if __name__=='__main__':
    ctx.prec=560
    M,n=start()
    b=rd('441/500');t=parameter(b)
    assert abs(t)<1 and 0 in b-bfun(t)
    print('new',meta()['sha256'],b.str(15),t.str(15),flush=True)
    e=compare(M,getref(M,n,t),*other(b))
    print('overlap',*(q.str(10) for q in e))
    assert max(e)<rd('1e-15')

