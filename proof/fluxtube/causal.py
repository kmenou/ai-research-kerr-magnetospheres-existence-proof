"""Exact sign of the leading squared-current term on the equator.
Obtain the cubic flux jet, then work entirely in Q[z,t]/m(t), where t is
the negative root. The test uses the original Boyer-Lindquist current.
"""
import series as c
from flint import fmpq as Q,arb as A,ctx
import sympy as S
from math import comb
ctx.prec=256
z,u=S.symbols('z u')
def poly(r):
    return sum((S.Rational(str(x))*u**i for i,x in enumerate(r.coeffs())),S.Integer(0))
def dec(r):return S.Rational(str(r))
def run(d):
    b=d*d
    f,o,h=c.build(b,1)
    a=dec(2*d/(1+b)); r=dec(2/(1+b))/z
    M=poly(c.modulus)
    def reduce(expr):
        return S.Poly(expr,u,z,domain=S.QQ).rem(S.Poly(M,u,z,domain=S.QQ)).as_expr()
    # f3=F3/(z-u). g is the wall slope.
    F3=reduce(sum(poly(v)*(z-u)**(i+1) for i,v in f[3].a.items()))
    g=1-dec(b*(1+2*b))*z**2+dec(2*b*(1+b))*z**3
    l=1/g; m=-F3/(z-u)/g**4
    O=dec(d)/4;O2=dec(d)*poly(o[2].scalar()); H2=dec(d)*poly(h[2].scalar())
    R=r*r+a*a; delta=R-2*r
    def dr(expr):return -z/r*S.diff(expr,z)
    # Write g^{A phi}-Omega g^{A T}=(A0+A2 x^2+...)/(Delta Sigma)
    # for x=t_latitude-1 and A=T,phi. L gives the linear current.
    den=delta*g**4*(z-u)
    def L(A0,A2):
        W0=A0/(delta*r*r)
        W2=A2/(delta*r*r)-a*a*W0/(r*r)
        w=dr(dr(l)*A0/(r*r))+2*((3*m-l)*W0+l*W2)
        return reduce(S.cancel(den*w/(r*r)))
    x=L(-2*a*r+O*(R*R-a*a*delta),O*a*a*delta+O2*l**2*(R*R-a*a*delta))
    y=L(delta-a*a+2*a*r*O,delta+2*a*r*O2*l**2)
    v=reduce(S.cancel(-2*H2*l**2*den/(r*r)))
    # x,y,v are the T, phi and radial coefficients times den.
    assert reduce(S.cancel(y-O*x-H2*2*l*dec(d)/4/delta*den))==0
    U=reduce(S.cancel((-1+2/r)*x*x-4*a/r*x*y+(R+2*a*a/r)*y*y+(r*r/delta)*v*v))
    D=(delta*z*z).expand()
    # Divide by Delta^2*z^6 exactly. The remaining denominator is
    # g^8 (z-u)^2, strictly positive on [0,1].
    W,rem=S.div(U,z**2*D**2,z,domain=S.QQ[u])
    assert rem==0
    W=S.Poly(W,z)
    t=c.root_ball()
    def value(p):
        return sum((A(Q(str(q)))*t**i for (i,),q in S.Poly(p,u).terms()),A(0))
    def bern(n):
        return [sum((value(W.nth(i))*Q(comb(j,i),comb(n,i)) for i in range(min(j,W.degree())+1)),A(0)) for j in range(n+1)]
    print('d',d,'a',a,'n',W.degree(),'root',t.str(12),flush=True)
    assert W.degree()==23
    co=bern(23)
    print('Bernstein',23,min(x.lower() for x in co).str(10),max(x.upper() for x in co).str(10),flush=True)
    assert d in (Q(1,2),Q(1))
    lo,hi=(A('.001319'),A('1.818')) if d==Q(1,2) else (A('.13295'),A(4041))
    assert all(lo<x<hi for x in co)
    zm=S.Rational(1,2)
    print('P^2 coefficient at z=1/2',value(W.eval(zm))*A(Q(1,64))/(A(Q(str(g.subs(z,zm))))**6*(A('0.5')-t)**2),flush=True)
    assert all(x>0 for x in co)
if __name__=='__main__':
    run(Q(1,2))
    run(Q(1))

