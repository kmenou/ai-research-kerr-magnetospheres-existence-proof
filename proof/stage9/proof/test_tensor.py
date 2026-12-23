"""Cross-check polynomial transformations against a direct Arb calculation."""
from tensor import *
from fractions import Fraction
import random
K=4
def at(A,T,R):
    return mul(mul(A,T),R[:,:T.shape[-1]].T)
def passcheck(T,B,loc):
    q=T-B
    assert all(0 in v for v in q.flat),(loc,max(float(x.abs_lower()) for x in q.flat))
def shift(F,sign=1):
    U=np.pad(F,((0,0),(0,1)),constant_values=a(0))
    return (U+sign*cmul(U.T).T)/2
def check(M,c,G,n,m):
    b=rd(M.bf)
    v=np.array(nodes(n),object)
    u=np.array(nodes(m),object)
    X=(v/(K-(K-1)*v))**8
    dr=(v*(1-rd(Fraction(K-1,K))*v)/8)[:,None]
    dr1=(1-2*rd(Fraction(K-1,K))*v[:,None])/8
    r,d,j=chebP(M.m-2,v)
    y=(rd(c.l)+rd(c.r-c.l)*u)[:,None]
    h=rd(c.r-c.l)
    T,T1,T2=chebP(c.n,u)
    U=mul(angP(c),G)
    W=[mul(t,U) for t in (T,T+y*T1/(2*h),T2/(4*h**2)+3*T1/(4*y*h))]
    L=[q[:,:1] for q in W]
    V=[q[:,1:] for q in W]
    I=[q.sum(axis=1,keepdims=True) for q in W]
    B=2*r+dr*d
    D=2*r+(3+dr1)*dr*d+dr**2*j
    H=L+[mul(q,r.T) for q in V]+[mul(q,B.T) for q in V[:2]]+[mul(V[0],D.T)]+I
    J=jet(c,encode(G))
    E=extras(c,encode(G),J)
    R=chebP(max(n,J.shape[-1]+16),v)[0]
    for i,w in enumerate(decode(J)):
        q=H[i]*y if i in (2,5,11) and c.l else H[i]
        passcheck(at(T,w,R),q,('jet',i))
    P=mul(T1,U)/(2*y*h)
    for i,w in enumerate(decode(E)):
        if i<2:q=(H[3+i]-I[i]+L[i])/(1-v)
        else:
            if i==2:q=mul(P[:,1:],r.T)
            else:q=H[5 if i==3 else (6 if i==9 else i-1)]
            q=q*v**(8 if i==9 else 16)
            if i in (2,3):
                if K==1:q+=P[:,:1] if i==2 else L[2]
            if i in (2,3,6) and c.l:q=q*y
        passcheck(at(T,w,R),q,('aux',i))
    # Unclear denominators with equation.evaluate, clearing afresh using
    # the two end fluxes. No tape, pair-product numerator or fast transform.
    F=1+L[0];A=1+I[0]
    Dc=(A*(2-y*y*A)*(1+L[1])*(1+b)+F*(2-y*y*F)*(1+I[1])*(1+b*(1-y*y*A)**2))/4
    Y=b*Dc**3*evaluate(b,X,y*y,*[z/b for z in H])
    Y*=rd(c.r)*y if c.l else rd(c.r)**2
    S=mul(mul(chebP(m-1,u)[0].T,Y),R[:,:n])
    Q=project(c,J,b,m,n)
    passcheck(decode(Q),S,'DCT')
    S=S*4/(m*n)
    S[:,0]/=2;S[0]/=2
    C=endq(S.T).T
    w=norm(c,Q)
    for k in range(6):
        if k<2 and not c.l:C=shift(C.T).T
        if k==2:
            for _ in range(3):C=shift(C)
        if k>=3:C=shift(C,-1)
        for j,z in enumerate(abs(C).sum(axis=0)):
            assert rd(w[k,j])>=z or (w[k,j]==0 and 0 in z),(k,j,w[k,j],z)
    print('passed panel',c.l,c.r,'grid',n,m,'coordinate',K,flush=True)
if __name__=='__main__':
    assert __debug__
    ctx.prec=520
    rand=random.Random(351457)
    M=Method(28,8,[17,15,18,19],Fraction(1,4096))
    G=np.array([a(rand.randrange(-2**32,2**32))*2**-54 for _ in range(M.N)],object).reshape(M.n,M.m)
    for c,n,m in zip(M.panels,(64,58,49,56),(33,24,29,64)):
        check(M,c,G[c.sl],n,m)
