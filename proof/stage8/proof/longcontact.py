"""Continuous comparison across radial coordinates and changing dyadic panels."""
from contacts import *
import os
def getchart(key,d):
    # Tensor reader uses the same 2^-320 storage and angular basis for both.
    src.data=Path(os.getenv('BASE8' if key in ('A','B') else 'BASE9',
                   '../data' if key in ('A','B') else '../../stage9/data'))/key
    M,n=start()
    if key=='T':
        assert Fr(meta()['scale'])==0 and Fr(meta()['center'])==d_input and n==1
        t=a(0)
    else:t=ofd(d)
    assert abs(t)<1
    h=meta()
    w=h.get('transform',1)
    assert w==1 and key in ['A','B'] or w==4 and key not in ['A','B']
    G=load(M)
    C=encode([t.chebyshev_t(k) for k in range(n)])
    print(key,w,h['sha256'],d.str(13),t.str(10),flush=True)
    return M,w,decode(combine(C,G))
def move(n,N):
    # Rows of the Taylor expansion of ((z-1/3)/(1-z/3))^k, 0<=k<n.
    E=np.full((n,N),a(0))
    E[0,0]=a(1)
    for k in range(1,n):
        E[k,0]=-E[k-1,0]/3
        for j in range(1,N):
            E[k,j]=E[k-1,j-1]+(E[k,j-1]-E[k-1,j])/3
    return mat(E)
@lru_cache(None)
def transform(c,l,r):
    A=angP(c)
    P=cder(A)
    W=A+(rd(c.l)/rd(c.r-c.l)+rd('1/2'))*P+cmul(P)/2
    if l==c.l and r==c.r:return A,W
    y=np.array(nodes(c.n+1),object)
    s=(rd(l)-rd(c.l)+rd(r-l)*y)/rd(c.r-c.l)
    B=mat(chebP(c.n,y)[0]).solve(mat(chebP(c.n,s)[0]))
    return (arr(B*mat(A)),arr(B*mat(W)))
def u16(A):
    for _ in range(16):
        T=np.pad(A,((0,0),(0,1)),constant_values=a(0))
        A=(T+cmul(T.T).T)/2
    return A
def compare(first,second,d,force=False):
    M,k,g=getchart(first,d)
    L,j,h=getchart(second,d)
    change=k!=j
    assert j==4
    N=870 if change else max(M.m,L.m)-1
    assert N>=max(M.m,L.m)-1
    D=move(M.m-1,N) if change else None
    rho=rd('1.019')
    B=(rd('7/3')**(M.m-2)*(rho/rd('1.5'))**N/(1-rho/rd('1.5'))) if change else a(0)
    W=np.cumprod([a(1)]+[rho]*(N+15))
    A=M if len(M.panels)>=len(L.panels) else L
    peak=[a(0),a(0)];t0=perf_counter()
    for u in A.panels:
        def part(K,H):
            c=next(c for c in K.panels if c.l<=u.l and c.r>=u.r)
            return tuple(mul(P,H[c.sl]) for P in transform(c,u.l,u.r))
        U=part(M,g);V=part(L,h)
        for i,(p,q) in enumerate(zip(U,V)):
            e=a(0)
            if change:
                e=B*sum(abs(p[:,1:]).flat)
                p=np.hstack((p[:,:1],arr(mat(p[:,1:])*D)))
            S=np.full((max(len(p),len(q)),N+1),a(0))
            S[:len(p),:p.shape[1]]+=p
            S[:len(q),:q.shape[1]]-=q
            # |(4-3u)^-16| < 1.006 in this ellipse
            err=abs(S[:,0]).sum()+rd('1.006')*(abs(u16(S[:,1:])).sum(axis=0)@W+2*e)
            peak[i]=max(peak[i],err.upper())
        print(u.r,*(x.str(6) for x in peak),round(perf_counter()-t0,2),flush=True)
    print('difference',*(x.str(10) for x in peak))
    assert max(peak)<rd('1e-14')
if __name__=='__main__':
    ctx.prec=510
    d_input=Fr(sys.argv[3])
    compare(*sys.argv[1:3],rd(sys.argv[3]))

