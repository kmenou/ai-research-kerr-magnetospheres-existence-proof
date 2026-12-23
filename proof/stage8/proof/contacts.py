"""Compare the physical trial functions and their angular rows across charts."""
import source as src
from source import *
def getref(key,d):
    if key=='6':
        src.data=Path(os.getenv('DATA6','../../stage6/data'))
        h=meta()
        with open(src.data/'reference.dat','rb') as f:
            assert hashlib.file_digest(f,'sha256').hexdigest()==h['sha256']
        assert Fr(h['gamma'])==Fr(1,10) and Fr(h['scale'])==Fr(2,5)
        M=Method(h['m'],8,h['deg'],Fr(1,11));n=h['n']
        assert M.n==771 and M.m==282 and len(M.panels)==31
        b=d*d
        t=(b-(1-b)/10)/(b+(1-b)/10)*5/2
        scale=b
    else:
        src.data=Path(os.getenv('BASE8','../data'))/key
        M,n=start()
        t=ofd(d)
        scale=a(1)
    assert abs(t)<1
    G=load(M)
    C=encode([t.chebyshev_t(k)*scale for k in range(n)])
    print(key,meta()['sha256'],d.str(14),t.str(10),flush=True)
    return M,combine(C,G)
def common(key1,key2,d):
    M,g=getref(key1,d)
    M1,g1=getref(key2,d)
    assert M.m==M1.m and M.deg==M1.deg
    h=np.array([a(0)]*2)
    for c in M.panels:
        def physical(u):
            T=jet(c,u[c.sl])
            E=extras(c,u[c.sl],T)
            R=decode(T[:2,:,:1]);V=decode(E[4:6])
            V[:,:,:1]+=R
            return V
        V=physical(g)-physical(g1)
        U=abs(V).sum(axis=1)@np.cumprod([a(1)]+[a('1.035')]*(V.shape[-1]-1))
        h=np.maximum(h,[t.upper() for t in U])
    print('difference masses',*(t.str(10) for t in h))
    assert max(h)<rd('1e-14')
if __name__=='__main__':
    ctx.prec=510
    common(sys.argv[1],sys.argv[2],rd(sys.argv[3]))

