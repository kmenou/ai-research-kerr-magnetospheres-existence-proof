"""Dyadic affine table for shape and coercivity bounds on complex contours.

The input is an exact fixed-point coefficient array, not a Newton solve.
"""
import sys
from pathlib import Path
sys.path.insert(0,'../numerical')
from refine import *
from functools import lru_cache

def cder(u):
    """Chebyshev derivative along row index (unshifted)."""
    L=np.full_like(u,a(0))
    for i in range(u.shape[0]-1,0,-1):
        L[i-1]=2*i*u[i]+(0 if i+1==len(u) else L[i+1])
    L[0]=L[0]/2
    return L
def cmul(u):
    """Multiply by Chebyshev argument. Caller provides a trailing zero."""
    assert all(v.is_zero() for v in u[-1])
    L=np.full_like(u,a(0))
    L[1:]=u[:-1]/2
    L[1]+=u[0]/2
    L[:-1]+=u[1:]/2
    return L
def endq(u):
    """[U(v)-U(1)]/(1-v)."""
    z=np.full_like(u,a(0))
    z[:-1]=-4*u[:0:-1].cumsum(axis=0).cumsum(axis=0)[::-1]
    z[0]=z[0]/2
    return z

def parts(M,g,c):
    U=mul(angP(c),g[c.sl])
    u=U[:,:1]
    V=U[:,1:]
    D=cder(U)
    W=U+(2*rd(c.l)/rd(c.r-c.l)+1)*D/2+cmul(D)/2
    w=W[:,:1]
    W=W[:,1:]
    D=cder(V.T)
    B=2*V+(D+cmul(D)).T/M.s
    ui=u+V.sum(axis=1,keepdims=True)
    wi=w+W.sum(axis=1,keepdims=True)
    return u,w,ui,wi,V,W,B,endq(V.T).T,endq(W.T).T

def powers(N,b=0,d=1):
    """matrix with columns T_j(b+d t) in power series."""
    P=np.full((N,N),a(0),object)
    P[0,0]=a(1)
    if N>1:P[0,1]=a(b);P[1,1]=a(d)
    for i in range(2,N):
        P[:,i]=2*b*P[:,i-1]-P[:,i-2]
        P[1:,i]+=2*d*P[:-1,i-1]
    return P
def affine_table(M,g,name,maxY=13,maxV=54,pan=22,mesh=32,degree=21,amax=13,fluct=None):
    # |v|+|1-v| <= (rho+1/rho)/2 required.
    rho=a(1035)/1000
    wp=np.cumprod(np.array([a(1)]+[rho]*(M.m-2),object))
    data=[parts(M,g,c) for c in M.panels]
    assert len(data)>=pan
    base=len(data)-pan
    tables=[data[base][k][:1,:] for k in range(9)]
    errors=[]
    for k,T in enumerate(tables):
        errors.append(max(((abs(V[k][:1]-T).sum(axis=0)+abs(V[k][1:]).sum(axis=0))*wp[:T.shape[1]]).sum().upper() for V in data[:base+1]))
    if fluct is None:fluct=[[a(0)]*9 for _ in data]
    errors=[e+max(t[k] for t in fluct[:base+1]) for k,e in enumerate(errors)]
    data=[(tables,errors)]+[(d,fluct[i]) for i,d in enumerate(data) if i>base]
    L=[pan,mesh,M.s]
    print('merged axis errors',*[float(z) for z in errors])
    vr=[mat(powers(maxV,a(2*j)/mesh-1,a(2)/mesh).T) for j in range(mesh+1)]
    def put(P,err):
        # All inputs and coefficients integral multiples of 2^-39
        sc=2**39
        x=np.empty(P.shape,dtype=np.int64)
        for k,v in enumerate(P.flat):
            i=int(round(float(v)*sc))
            assert abs(i)<2**52,(j,v,i,P.shape)
            x.flat[k]=i
            err+=abs(v-a(i)/sc)
        # greedily remove tiny entries
        tol=1 if P.size<10 else 4
        omitted=np.abs(x)<=tol
        x[omitted]=0
        err+=a(tol)*int(omitted.sum())/sc
        e=int(float(err)*sc)+4
        assert a(e)/sc>err and e<2**52
        m=len(x);L.extend([e,m])
        for row in x:
            n=int(np.flatnonzero(row).max(initial=-1))+1
            L.extend([n]+row[:n].tolist())
        return float(a(e)/sc)
    for j,(T,err) in enumerate(data):
        mx=[]
        for k,co in enumerate(T):
            Y=min(maxY,co.shape[0]);N=min(maxV,co.shape[1])
            V=co[:Y,:N]
            # cheb truncation
            rest=err[k]+(abs(co[Y:,:]).sum(axis=0)*wp[:co.shape[1]]).sum()
            rest+=(abs(co[:Y,N:]).sum(axis=0)*wp[N:co.shape[1]]).sum()
            S=mat(powers(Y))*mat(V)
            if N==1:
                mx.append(put(arr(S),rest))
                continue
            assert N==maxV
            ee=[]
            for P in vr:
                v=arr(S*P)
                # disc |mesh*v − j| <= 1
                mag=rest+abs(v[:,degree:]).sum()
                ee.append(put(v[:,:degree],mag))
            mx.append(max(ee))
        print('table',j,*['%.1g'%q for q in mx])
    Path(name).write_text(' '.join(map(str,L))+'\n')
if __name__=='__main__':
    ctx.prec=376
    f=sys.argv[1]
    M,g=restore(f)
    affine_table(M,g,sys.argv[2])

