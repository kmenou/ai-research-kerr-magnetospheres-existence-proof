"""Run in stage8/proof, for all regular grids using DATA to change the input."""
import sys,os
sys.path.insert(0,os.getcwd())
from observable import *
N=24
def normalized(n):
    c,s=param()
    r=(1-s**2).sqrt()
    z=-s/(1+r)
    assert 0<s<rd('.700001') and abs(z)<rd('.41') and c>rd('1e-11')
    m=172
    a0=[(2/r-1)/c]+[4*z**k/(r*c) for k in range(1,m+1)]
    b=np.full(2*m+1,a(0))
    for j,x in enumerate(a0):
        for i,w in enumerate(a0):
            v=x*w/2
            b[i+j]+=v
            b[abs(i-j)]+=v
    # first n+2m coefficients, then keep N and add a tail
    L=np.full((n+2*m,n),a(0))
    for k in range(n):
        for j,v in enumerate(b):
            L[k+j,k]+=v/2
            L[abs(k-j),k]+=v/2
    return L.T
def rowscaled(c,Z):
    D=basis(c,Z)
    assert abs(D).sum()<8
    return mul(D.reshape(-1,len(Z)),R0).reshape(4,c.n+1,-1)

def ceiling(u):
    d=abs(float(u.upper()))*(1+1.e-8)+1.e-19
    assert u<rd(d) and d<1.e-3
    return d
def rows(c,Z,density):
    n=max(32,int((c.r-c.l)*density))
    n=1<<int(n-1).bit_length()
    assert n&(n-1)==0
    D=rowscaled(c,Z)
    T=np.transpose(D,(1,0,2))
    # Derivative in local angular variable X in [-1,1]
    # of all Chebyshev polynomials on this panel.
    V=T.reshape(len(T),-1)
    U=cder(V)
    W=cder(U)
    rem=abs(W).sum(axis=0).reshape(4,-1).sum(axis=1)/(2*n*n)
    rem+=abs(T[:,:,N:]).sum(axis=(0,2))
    rem=np.array([ceiling(v) for v in rem])
    A=np.zeros((len(T),4,N,2),object)
    A[:,:,:,0]=T[:,:,:N]
    A[:len(U),:,:,1]=U.reshape(len(U),4,-1)[:,:,:N]/n
    H=A.reshape(len(A),-1)
    v=(2*np.arange(n)+1-n)/n
    y=(c.l+c.r)/2+v*(c.r-c.l)/2
    y1=np.full(n,(c.r-c.l)/(2*n))
    # endpoint and no-gap tests also performed in the compiled checker
    for i in range(0,n,256):
        z=v[i:i+256]
        t=np.array([[a(float(x)).chebyshev_t(k) for k in range(len(T))] for x in z],object)
        L=mul(t,H)
        B=np.array(L,float)
        err=abs(L-B)
        assert all(e<rd('1e-14') for e in err.flat)
        yield np.column_stack([y[i:i+len(z)],y1[i:i+len(z)],np.tile(rem,(len(z),1)),B])
if __name__=='__main__':
    ctx.prec=316
    M,n=start()
    R0=normalized(n); Z=traces(M)
    print('input',meta()['sha256'],Z.shape,flush=True)
    d=int(sys.argv[2])
    assert d>=1024 and d&(d-1)==0
    count=0
    with open(sys.argv[1],'wb') as f:
        c,s=param()
        u,v=float(c),float(s)
        assert abs(c-a(u))<abs(c)*2.**-50 and abs(s-a(v))<2.**-50
        np.array([u,v],'<f8').tofile(f)
        for i,c in enumerate(M.panels):
            for R in rows(c,Z,d):
                count+=len(R)
                R.astype('<f8').tofile(f)
            print(i,c.l,c.r,count,R[0,2:6].max(),flush=True)
    print('angular table complete',count)

