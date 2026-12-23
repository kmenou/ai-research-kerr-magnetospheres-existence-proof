"""Equatorial rotation from the last row of the dyadic integer array."""
from source import *
from flint import arb_poly
def readwall(M):
    # The last column of the angular basis specifies er * d/dy at y=1.
    # The value there of each perturbation is exactly zero.
    h=meta()
    b=h['bits'];n=h['n']
    i,j,k,l=h['chunks'][-1]
    w=b//8+2
    assert j==M.n and M.panels[-1].idx[-1]==M.panels[-1].n
    with (data/'reference.dat').open('rb') as f:
        f.seek(k)
        g=zlib.decompress(f.read(l))
    T=np.frombuffer(g,np.uint8).reshape(w,n,j-i,M.m)[:,:,-1,:].transpose(1,2,0).copy()
    def undo(v):
        u=int.from_bytes(v.tobytes(),'little')
        return a((u>>1)^-(u&1))
    return np.array([undo(v) for d in T for v in d],object).reshape(n,M.m)/(2**(b+1)*rd(M.panels[-1].er))

def traces_poly(G):
    S=np.stack((G[:,0],G.sum(axis=1)),axis=1)
    U=mul(powers(len(G)),S)
    return [arb_poly(list(z)) for z in U.T]
def evaluate(P,t):
    b=bfun(t)
    qo=1+b*P[0](t)
    qi=(1+b*P[1](t))/(1+b)
    assert qo>0 and qi>0
    return (qo-qi)/(2*(qo+qi))
if __name__=='__main__':
    ctx.prec=280
    M,n=start()
    G=readwall(M)
    P=traces_poly(G)
    W=[evaluate(P,a(2*k+1-1024,1)/1024)+a(0,rd('1e-13')) for k in range(1024)]
    print('wall lower',min(x.lower() for x in W).str(12),'upper',max(x.upper() for x in W).str(12))
    assert min(W)>rd('.003')
    print('equatorial sign passed')

