"""Arb transfer matrices for constant weights. Only exact rational parameters."""
import sys
import numpy as np
from flint import arb as a, fmpq as Q, ctx
ctx.prec=170
def pars():
    R=Q(10021,10000)
    for j,b in enumerate([2900,2960,5300,5400,7470,7570,9575,9685,10110]):
        B=Q(b,1000)
        yield B*(B-1)*(1/R if j%2 else R)
    for x in [72,90]:
        yield x*R
        yield x/R
    # Two additional comparison factors for testing the cubic
    for d in [R,Q(10005,10000),Q(100020,100000)]:
        yield 6*d
        yield 6/d
    yield Q(6013,1000)*Q(100000,100006)
    yield Q(6013,1000)*Q(100006,100000)
pars=list(pars())
def step(N,i,la):
    B=2*(N-i)
    P=i*(2*N-i)
    if i==0:
        # regular solution only. argument N*t
        v=a(1);u=a(1);d=a(0)
        for k in range(60):
            v*=(k*(k+5)-la)/((k+1)*(k+3)*B)
            u+=v
            d+=(k+1)*v
            if k>=10 and abs(v)<a('1e-46'):break
        assert k<59
        return u+a(0,'1e-40'),a(0),d+a(0,'1e-40'),a(0)
    assert i>=8
    X,Y,Z,T=a(1),a(1),a(0),a(1)
    u,v,r,s=a(1),a(0),a(0),a(1)
    for k in range(164):
        A=(k*(k+5)-la)/(P*(k+1)*(k+2))
        C= -a(B*(k+3))/(P*(k+2))
        w=A*u+C*v
        h=A*r+C*s
        X+=w;Y+=h;Z+=w*(k+2);T+=h*(k+2)
        if k>=10 and (abs(w)+abs(h)+abs(v)+abs(s))<a('1e-46'):break
        u,v=v,w
        r,s=s,h
    assert k<163
    return tuple(x+a(0,'1e-40') for x in (X,Y,Z,T))
def matrix(N,i,la):
    if i==0 or i>=8:return step(N,i,la)
    # Stepping with N'=8N, then returning to the N-scaled velocity
    x,y,z,t=a(1),a(0),a(0),a(1)/8
    for j in range(8*i,8*i+8):
        A,B,C,D=step(8*N,j,la)
        x,y,z,t=A*x+B*z,A*y+B*t,C*x+D*z,C*y+D*t
    return x,y,8*z,8*t
def save(f,n,la):
    lam=a(la)
    assert 0<lam<100
    A=np.array([matrix(n,i,lam) for i in range(n)],object)
    B=np.array(A,float)
    assert all(abs(x-a(float(y)))<a(2)**-49*abs(a(float(y)))+a('1e-32') for x,y in zip(A.flat,B.flat))
    assert max(abs(B.ravel()))<2.
    B.astype('<f8').tofile(f)
if __name__=='__main__':
    N=int(sys.argv[1])
    assert N==4096
    with open(sys.argv[2],'wb') as f:
        for j,la in enumerate(pars):
            save(f,N,la)
            print(j,la,float(la),flush=True)

