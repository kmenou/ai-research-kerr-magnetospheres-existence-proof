"""A residual bound for the uncut second-order slow-spin comparison.
Four slots of a jet record value, b derivative, X derivative and mixed derivative.
The optional identity at b=0 uses a polynomial ring over the rationals."""
from flint import arb as A,ctx
from sys import argv
ctx.prec=120
class Jet:
    def __init__(self,v,b=0,x=0,t=0):self.v,self.b,self.x,self.t=v,b,x,t
    def __add__(a,w):
        if not isinstance(w,Jet):return Jet(a.v+w,a.b,a.x,a.t)
        return Jet(a.v+w.v,a.b+w.b,a.x+w.x,a.t+w.t)
    __radd__=__add__
    def __neg__(a):return Jet(-a.v,-a.b,-a.x,-a.t)
    def __sub__(a,w):return a+-w
    def __rsub__(a,w):return -a+w
    def __mul__(a,w):
        if not isinstance(w,Jet):return Jet(a.v*w,a.b*w,a.x*w,a.t*w)
        return Jet(a.v*w.v,a.v*w.b+a.b*w.v,a.v*w.x+a.x*w.v,
                   a.v*w.t+a.t*w.v+a.b*w.x+a.x*w.b)
    __rmul__=__mul__
    def __truediv__(a,w):return Jet(a.v/w,a.b/w,a.x/w,a.t/w)
    def __pow__(a,i):return a*a if i==2 else a*a*a if i==3 else None
def numerator(b,X,p,f,r,s,i):
    # f, r, s = phi, phi', X phi'' and i = phi(1).
    P=(1-p)*(2-p);Q=2-6*p+3*p*p
    a=2-p;F=1-b*i*P;w=1-b*i*Q
    e=F*(2-p*F); c=1+b*(1-p*F)**2
    ed=2*(1-p*F)*w-e
    cd=-2*b*p*(1-p*F)*w
    A=e*(1+b);B=a*w*c
    Ad=ed*(1+b)
    Bd=-p*w*c+a*b*p*6*(1-p)*i*c+a*w*cd
    D=(A+B)/4;Dd=(Ad+Bd)/4
    O=A/8
    O1=(Ad*D-A*Dd)/8
    L=e*a*(1+b)/8
    Ld=(ed*a-e*p)*(1+b)/8
    L2=L*((L+Ld)*D-L*Dd)
    H=(1+b)/2;M=(1-X)*(1-b*X)
    F=1-b*f*P;w=1-b*f*Q
    t=F*p; S=F*(2-t); T=6*f*(1-p)
    R=1+b*X*X
    sig=1+b*X*X*(1-t)**2
    RB=H*X*X*D-R*O; cc=H*D-b*p*S*O
    A=M*X*X
    N=A*cc**2-p*S*b*RB**2
    kt=2*(1-t)*((-RB**2-A*cc*(2*O))*sig+X*X*N)
    ko=S*sig*(R*RB-A*cc)
    kx=((2-3*(1+b)*X+4*b*X*X)*cc**2-4*b*p*S*RB*(H*D-b*O))*sig-2*b*(1-t)**2*N
    # Differentiate X times phi_X as one product to include X phi_XX at zero.
    V=X*r
    if isinstance(V,Jet):V.x+=s.v*X.x
    D1=S+p*M*b*b*(P*V)**2
    G=sig*N*D1*T*D-w*(S*kt*w*D+ko*D1*O1)-(sig*w)**3*L2
    # X times radial divided by (1-X).
    R1=(1-b*X)*w*D*(sig*N*(-w*P*s-2*b*X*P*Q*r*r)-w*X**2*kx*P*r)
    return G,R1
def test():
    import sympy as S
    X,p,f,r,i=S.symbols('X p f r i')
    s=(6*f/X-2-2*X-(2-3*X)*r)/(1-X)
    g,h=numerator(S.Integer(0),X,p,f,r,s,i)
    assert S.expand(g+S.cancel(X*(1-X)*h))==0
    print('zero coefficient vanishes')
def bounds(n):
    b=Jet(A('0 +/- 1e-15'),A(1))
    hi=A(0);res=[hi]*2
    for k in range(n):
        X=Jet(A(2*k+1,1)/(2*n),0,A(1))
        f=Jet(X.v*A('.55 +/- .05'),0,A(0,3))
        r=Jet(A(0,3));s=Jet(A(0,30))
        i=Jet(A('.56765 +/- .001'))
        for l in range(n):
            p=Jet(A(2*l+1,1)/(2*n))
            g,h=numerator(b,X,p,f,r,s,i)
            # |G_b|/(X(1-X)) <= 2 sup |G_bX|
            res=[max(a,(b/(1-p.v/2-A('1e-12'))**3).abs_upper()) for a,b in zip(res,[g.t,h.b])]
    print('n',n, *(x.str(8) for x in res), 'total', (2*res[0]+res[1]).str(9))
    assert 2*res[0]+res[1]<100
if __name__=='__main__':test();bounds(int(argv[1]))
