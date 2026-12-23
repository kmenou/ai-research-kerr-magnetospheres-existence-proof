"""Independent fixed-point interval tensor certificate.
Small matrices and cosines entering the checker are enclosed by Arb.
"""
import sys,ctypes as ct,struct
from pathlib import Path
sys.path[:0]=['../trial','../numerical']
from tail import *
from program import tape
from time import perf_counter
lib=ct.CDLL(str(Path(__file__).resolve().parent/'kernel.so'))
ball=np.dtype('V64')
for name in ('jet','masses','tensor','norms','combine'):
    getattr(lib,name).restype=None
def addr(z):
    assert z.flags.c_contiguous
    return ct.c_void_p(z.ctypes.data)
def encode(x):
    sc=a(2)**320
    assert ctx.prec>=405
    zero=bytes(64);r=struct.pack('<d',1.)
    def to(v):
        if not isinstance(v,a):v=rd(v)
        if v.is_zero():return zero
        q=v*sc
        i=int((q.mid()+a(.5)).floor().mid().unique_fmpz())
        assert abs(q-i)<1
        return i.to_bytes(56,'little',signed=True)+r
    x=np.asarray(x,object)
    return np.frombuffer(b''.join(to(v) for v in x.flat),ball).reshape(x.shape)
def decode(t):
    def one(b):
        n=int.from_bytes(b.tobytes()[:56],'little',signed=True)
        v=struct.unpack('<d',b.tobytes()[56:])[0]
        return a(n,v)*a(2)**-320
    return np.array([one(x) for x in t.flat],object).reshape(t.shape)
@lru_cache(None)
def table(n):
    if n==1:return np.zeros(1,ball)
    co=lambda k:a.cos_pi_fmpq(Q(k,2*n))
    if n%2:return encode([co((2*j+1)*k) for j in range(n) for k in range(n)])
    return np.r_[encode([1/(2*co(2*j+1)) for j in range(n//2)]),table(n//2)]
@lru_cache(None)
def nodes(n):
    return [(1+a.cos_pi_fmpq(Q(2*j+1,2*n)))/2 for j in range(n)]
@lru_cache(None)
def rgrid(n):return encode([(v/(4-3*v))**8 for v in nodes(n)])
@lru_cache(None)
def agrid(m,c):
    y=[rd(c.l)+rd(c.r-c.l)*v for v in nodes(m)]
    if c.l:return encode([[1/t,t*t,rd(c.r)*t] for t in y])
    return encode([[1,t*t,rd(c.r)**2] for t in y])
@lru_cache(None)
def angular(c):
    U=angP(c)
    D=cder(U)
    W=U+(2*rd(c.l)/rd(c.r-c.l)+1)*D/2+cmul(D)/2
    return encode([U,W,trow(W,c)])
@lru_cache(None)
def program():
    op,out,den,cons=tape()
    assert op.dtype==np.int32 and op.shape[1]==3
    for k,(t,i,j) in enumerate(op):
        assert 0<=t<=2 and 0<=i<k+15+len(cons) and 0<=j<k+15+len(cons)
    return op,out,encode(cons)
def masses(T):
    z=np.empty(T.shape,float)
    lib.masses(T.size,addr(T),addr(z))
    return z
def combine(t,g):
    assert g.shape[0]==len(t)
    r=np.empty(g.shape[1:],ball)
    lib.combine(len(t),r.size,addr(t),addr(g),addr(r))
    return r
def pad(g):
    a=np.zeros((len(g),g.shape[1]+2),ball)
    a[:,:-2]=g
    return a
def jet(c,g):
    P=angular(c)
    g=pad(g)
    n=g.shape[1]-1
    assert P.shape==(3,c.n+1,len(g))
    T=np.zeros((12,c.n+1,n),ball)
    lib.jet(c.n+1,len(g),n,addr(P),addr(g),addr(T))
    return T
def project(c,T,b,m,n):
    U=np.empty((m,n),ball)
    X=rgrid(n); E=agrid(m,c); A=table(m); R=table(n)
    op,idx,C=program()
    t=encode(b)
    lib.tensor(c.n+1,T.shape[2],m,n,addr(A),addr(R),addr(T),
               addr(E),addr(X),addr(t),len(C),addr(C),len(op),addr(op),idx,addr(U))
    return U
def norm(c,U):
    m,n=U.shape
    F=encode(a(4)/(m*n))
    z=np.empty((6,n+8))
    lib.norms(m,n,addr(U),addr(F),int(not c.l),addr(z))
    return z
radii=['1.003','1.004','1.005','1.006','1.007','1.008','1.009','1.010','1.011','1.012','1.013','1.014','1.015','1.016','1.017','1.018','1.019']
@lru_cache(None)
def weights(n):
    return np.cumprod(np.array([[a(1)]+[rd(t)]*(n-1) for t in radii],object),axis=1)
def upper(q):
    z='%.8e'%(float(q.upper())*1.0000001)
    assert rd(z)>q
    return z
def row(c,T,b,n,m,alias):
    U=project(c,T,b,m,n)
    v=norm(c,U)
    w=weights(n+8)
    Q=mul(af(v),w.T)+rd(alias)*2
    return [n,m,[[upper(x) for x in row] for row in Q]]
def quick(M,g,sel):
    g=encode(g)
    start=perf_counter()
    for i in sel:
        c=M.panels[i]
        t0=perf_counter()
        T=jet(c,g[c.sl])
        m=96 if not c.l else (144 if c.last else 16*((c.n*2+23)//16))
        n=768
        v=row(c,T,rd(M.bf),n,m,'0')[2]
        print(i,n,m,*(('%.2g'%float(z[5])) for z in v),'%.3f %.3f'%(perf_counter()-t0,perf_counter()-start),flush=True)
if __name__=='__main__':
    ctx.prec=492
    M,g=restore('../../tmp9/trials/'+sys.argv[1]+'.json')
    quick(M,g,list(map(int,sys.argv[2:])) or range(31))


lib.extras.restype=None
@lru_cache(None)
def pdiff(c):return encode(trow(angP(c),c))
def extras(c,g,T):
    g=pad(g)
    n=T.shape[2]
    y=np.zeros((10,c.n+1,n+16),ball)
    D=pdiff(c)
    lib.extras(c.n+1,len(g),n,addr(D),addr(g),addr(T),addr(y))
    return y

