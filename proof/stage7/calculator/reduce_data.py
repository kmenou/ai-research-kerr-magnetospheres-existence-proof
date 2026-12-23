"""Loss-bounded field tables for the evaluator. Use on the full archive."""
import hashlib
import json
import math
import sys
import zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np

HERE=Path(__file__).resolve().parent
BITS=96
SHIFT=208-BITS
WIDTH=14
UNIT=1<<SHIFT
def unpack(blob,shape):
    b=np.frombuffer(zlib.decompress(blob),np.uint8).reshape(28,-1)
    # Build integers from machine-size groups, retaining every bit.
    c=np.ascontiguousarray(b.T)
    def decode(start,n):
        return np.ascontiguousarray(c[:,start:start+n]).view('<u'+str(n)).ravel().astype(object)
    I=(((((decode(24,4)<<64)+decode(16,8))<<64)+decode(8,8))<<64)+decode(0,8)
    return ((I>>1)^(-(I&1))).reshape(shape)

def rnd(x,m=1):
    return (x + m*(UNIT//2))//(m*UNIT)

def panel(raw,n,l,r,sl,sr):
    """Return coefficient array in order spin, angular, radial."""
    assert raw.shape[1]==n+1
    many,_,rad=raw.shape
    T=np.empty((many,n+1,rad),object)
    miss=[2*n//3,2*n//3+1,n-1,n]
    keep=[i for i in range(n+1) if i not in miss]
    T.fill(0)
    T[:,keep,:]=raw[:,2:-2,:]
    out=rnd(T)
    m1,m2=[F(r-l)/(2*F(s)) for s in (sl,sr)]
    den=math.lcm(m1.denominator,m2.denominator)
    left=raw[:,1,:]*int(den*m1)
    right=raw[:,-1,:]*int(den*m2)
    for parity in range(2):
        sign=(-1)**parity
        inds=np.array([i for i in keep if i%2==parity])
        I,J=[i for i in miss if i%2==parity]
        # 2 den times the remaining value and derivative moment
        u=(raw[:,-2,:]+sign*raw[:,0,:]-2*T[:,inds,:].sum(1))*den
        v=right-sign*left-(2*den)*((inds**2)[None,:,None]*T[:,inds,:]).sum(1)
        m=2*den*(J*J-I*I)
        out[:,I,:]=rnd(J*J*u-v,m)
        out[:,J,:]=rnd(v-I*I*u,m)
    if np.any(abs(out)>=(1<<(8*WIDTH-1))):
        raise OverflowError('coefficient')
    return out

def pack(arr):
    data=2*arr
    data[data<0]=-data[data<0]-1
    g=np.empty((WIDTH,arr.size),np.uint8)
    t=data.ravel()
    for i in range(WIDTH):
        g[i]=t&255
        t=t>>8
    assert not any(t)
    return zlib.compress(g.tobytes(),5)

def reduce_one(dst,stage):
    root=HERE.parents[1]/('stage'+str(stage))/'data'
    h=json.loads((root/'reference.json').read_text())
    f=open(root/'reference.dat','rb')
    assert hashlib.file_digest(f,'sha256').hexdigest()==h['sha256']
    f.seek(0)
    assert h['bits']==208 and h['m']==282 and h['n']<=96
    edges=[0.]+[2.**i for i in range(-30,0)]+([.8125] if stage==5 else [])+[1.]
    assert len(h['deg'])==len(h['chunks'])==len(edges)-1
    entries=[]
    prev=None
    sr=None
    path=dst/f'table{stage}.bin'
    with path.open('wb') as out:
        for j,(n,l,r,chunk) in enumerate(zip(h['deg'],edges,edges[1:],h['chunks'])):
            i,k,off,size=chunk
            assert n<=82 and (r-l)*6>=r and off==f.tell()
            a=unpack(f.read(size),(h['n'],k-i,h['m']))
            if prev is not None:
                a=np.concatenate([prev,a],axis=1)
            prev=a[:,-2:,:].copy()
            if j==0:
                a=np.insert(a,1,0,axis=1)
            if j==len(h['deg'])-1:
                a=np.insert(a,a.shape[1]-1,0,axis=1)
            sl=sr
            sr=(r-l)/(n*n)
            W=panel(a,n,l,r,sl or sr,sr)
            blob=pack(W)
            entries.append([l,r,n,out.tell(),len(blob),hashlib.sha256(blob).hexdigest()])
            out.write(blob)
            print(stage,j,n,len(blob),out.tell(),flush=True)
        assert not f.read(1)
    meta={k:h[k] for k in ['gamma','scale','sha256','n','m']}
    meta.update(stage=stage,bits=BITS,width=WIDTH,blocks=entries)
    (dst/f'table{stage}.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(path,hashlib.sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    dst=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'data'
    dst.mkdir(exist_ok=True,parents=True)
    for i in (list(map(int,sys.argv[2:])) or [3,4,5,6]):
        reduce_one(dst,i)

