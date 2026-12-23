"""Exact dyadic data at the input to every check."""
from tensor import *
import hashlib,zlib,json,os
from fractions import Fraction as Fr
data=Path(os.environ.get('DATA','../data'))
work=Path(os.environ.get('OUTPUT','../../tmp3/cert'))
def meta():
    return json.loads((data/'reference.json').read_text())
def start():
    if not __debug__:raise RuntimeError('assertions are required')
    assert sys.byteorder=='little'
    work.mkdir(exist_ok=True,parents=True)
    h=meta()
    with open(data/'reference.dat','rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()==h['sha256']
    n=h['n']
    assert Fr(h['gamma'])==Fr(71,200) and Fr(h['scale'])==Fr(7,20)
    assert h['bits']%8==0 and 0<h['bits']<=256 and 0<n<=122
    G=Method(h['m'],8,h['deg'],Fr(2,5))
    assert G.n==789 and G.m==282 and len(G.panels)==len(h['chunks'])==31
    assert all(14<c.n<=70 and c.r==2.**(i-30) and c.l==(c.r/2 if i else 0) for i,c in enumerate(G.panels))
    assert G.panels[0].first and G.panels[-1].last
    return G,n
def bfun(z):
    x=rd(71)/200;t=rd(7)*z/20
    return x*(1+t)/(1-t+x*(1+t))
def load(M,a0=0,b0=None,first=False):
    h=meta()
    bits=h['bits'];n=h['n']
    b0=n if b0 is None else b0
    assert 0<=a0<b0<=n
    w=bits//8+2
    sh=(320-bits)//8
    A=np.zeros((b0-a0,M.panels[0].sl.stop if first else M.n,M.m),ball)
    j=0
    with open(data/'reference.dat','rb') as f:
        for c,(i,j1,pos,T) in zip(M.panels,h['chunks']):
            assert j==i and i<j1<=M.n and j1==c.sl.stop and f.tell()==pos
            F=zlib.decompress(f.read(T))
            V=np.frombuffer(F,np.uint8).reshape(w,n,j1-i,M.m)[:,a0:b0]
            # Reconstruct ((code >> 1) xor -(code & 1)) << (320-bits),
            # sign extended into the first 56 little endian bytes.
            block=A[:,i:j1,:].view(np.uint8).reshape(b0-a0,j1-i,M.m,64)
            mask=(V[0]&1)*np.uint8(255)
            v=V>>1
            v[:-1]|=V[1:]<<7
            block[...,sh:sh+w]=(v^mask).transpose(1,2,3,0)
            block[...,sh+w:56]=mask[...,None]
            j=j1
            if first:return A
        assert j==M.n and not f.read(1)
    return A
if __name__=='__main__':
    ctx.prec=485
    M,n=start()
    t=perf_counter()
    g=load(M)
    print('loaded',g.shape,perf_counter()-t,flush=True)
    print('tails',*[float(x) for x in masses(g).max(axis=(1,2))[::6]])

