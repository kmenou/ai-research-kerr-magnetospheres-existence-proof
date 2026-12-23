"""Auxiliary real-axis estimates. Positive matrix bounds for all BLAS errors."""
from source import *
K=1
def approx(P):
    x=np.asarray(P,float)
    y=af(x)
    assert all(abs(v-z)<rd0*abs(z)+tiny for v,z in zip(P.flat,y.flat))
    return x
def mult(R,d):
    S=np.pad(R,((0,1),(0,0)),constant_values=a(0))
    return S+d*(cmul(S)-S)/2  # multiply by 1-d*(1-u)
def rad(m):
    # exact Chebyshev action, then real positive taper
    I=np.full((m,m),a(0),object)
    np.fill_diagonal(I,a(1))
    P=np.pad(I,((0,2),(0,0)),constant_values=a(0))
    def deriv(x):
        D=cder(x)
        U=(D+cmul(D))/8
        if K==4:U=U-rd('.75')*(U+cmul(U))/2
        return U
    B=2*P+deriv(P)
    J=B+deriv(B)
    A=np.hstack([B,J])
    rr=[]
    for q in range(2):
        for _ in range(8):A=mult(A,1)
        if K==4:
            for _ in range(16):A=mult(A,a(1)/2)
        rr.extend(np.split(A.copy(),2,axis=1))
    return [approx(x).T.copy() for x in rr]
def calc(M):
    c0,s0=param()
    G=load(M)
    p=len(G)
    r=(1-s0*s0).sqrt()
    z=-s0/(1+r)
    N=150
    assert abs(z)<rd('.41')
    L=np.full((p+N,p),a(0),object)
    for j in range(p):
        L[j,j]=(2/r-1)/c0
        for k in range(1,N+1):
            u=2*z**k/(r*c0)
            L[j+k,j]+=u
            L[abs(j-k),j]+=u
    L=approx(L)
    R=rad(M.m-1)
    spin=(abs(L)+1.e-46).sum(axis=0)
    assert abs(L).max()<1.e12 and max(abs(r).max() for r in R)<1.e11
    v=np.zeros(4)
    print('grid',M.m,p,K,flush=True)
    start=perf_counter()
    for i,c in reversed(list(enumerate(M.panels))):
        P=approx(angP(c))
        assert abs(P).max()<1.e5
        V=np.ascontiguousarray(G[:,c.sl,1:])
        g=masses(V)
        assert g.max()<1.e4
        b=V.view(np.uint8).reshape(*g.shape,64)
        g[b[...,55]>=128]*=-1
        h=L@g.reshape(p,-1)
        f=P@h.reshape(len(L),g.shape[1],g.shape[2])
        bound=spin@(abs(g)+1.e-82).reshape(p,-1)
        bound=(abs(P)+1.e-46).sum(axis=0)@bound.reshape(g.shape[1],g.shape[2])
        w=f.reshape(-1,g.shape[2])
        for j,r in enumerate(R):
            z=np.abs(w@r).sum()
            mag=bound@(abs(r)+1.e-46).sum(axis=1)
            x=(z+mag*2.e-11)*(1+1.e-8)+1.e-30
            assert np.isfinite(x) and mag>=0 and z>=0
            v[j]=max(v[j],x)
        print(i,' '.join('%.9g'%z for z in v),round(perf_counter()-start,1),flush=True)
    print('bounds',*v,flush=True)
    return v
if __name__=='__main__':
    ctx.prec=250
    rd0=rd('1e-13')
    tiny=a(2)**-200
    M,n=start()
    assert M.m<=350 and max(M.deg)<=50 and 0<dfun(1)<rd('.016')
    assert dfun(-1)>rd('1e-11') and param()[1]<rd('.70')
    z=calc(M)
    assert z[0]<.03999 and z[1]<.02999
    print("real jets passed")
