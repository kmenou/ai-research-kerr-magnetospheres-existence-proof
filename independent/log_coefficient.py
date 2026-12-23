"""Exact coefficient of x^6 log x in the normalised split-monopole power, x = 2 M Omega_H, by matched asymptotics.

Conventions: M=1, mu=cos(theta), s=1-mu^2, near variable X=r_+/r, far variable rb = Omega r (Omega=Omega_H/2=x/4 at leading order),
so rb = x/(2X).  Flux psi = 1-mu + ..., rotation Omega=(Omega_H/2)(1+w(mu)).  Every step below is checked symbolically.

Near zone, order x^2:   psi_2 = s mu phi(X),  (X^2(1-X)phi')' - 6 phi = -2X-2X^2,  phi = X/2 + X^2(c - (1/10) log X)+...
Far zone (flat, linearised about the rotating monopole), with frame-dragging source at order eps = x^3/4.
Two pieces of log x reach the horizon at order x^6:
  (1) rotation w_L forced by  -(x^4 log x/40)(s mu/rb^2 + B(mu)),
  (2) the resonant term eps*D2*s*mu*rb^3 log rb of the order-x^3 far field.
Dropping (2) reproduces the published value -0.0027081; keeping it gives (9-pi^2)/875.
"""
from sympy import *
mu, r, X, L = symbols('mu r X L', positive=True); s = 1-mu**2; w = Function('w')(mu)
def far(eta, om, cur):
    """linearised force-free stream equation in flat space about psi0=1-mu, Omega=1, I0=s (left side)"""
    lap = diff(eta, r, 2)+s/r**2*diff(eta, mu, 2)
    return (1-r**2*s)*lap-2*r*s*diff(eta, r)+2*s*mu*diff(eta, mu)-2*(1-3*mu**2)*eta-4*om*s*mu+s**2*diff(om, mu)-diff(s*cur, mu)
def near(h): return diff(X**2*(1-X)*diff(h, X), X)-6*h                       # l=2 near-zone operator
ok = lambda e: simplify(expand(e)) == 0
# --- near zone order x^2: coefficient of X^2 log X
c, k = symbols('c k'); ph = X/2+X**2*(c+k*log(X)); res = expand(near(ph)+2*X+2*X**2)
kk = solve(series(res/X**2, X, 0, 1).removeO().subs(log(X), 0), k)[0]; assert kk == Rational(-1, 10)
# --- (1) exact far solution carrying the logarithm
B = Rational(7, 15)*mu-Rational(2, 3)*mu**3+mu**5/5; eta = s*mu/r**2+B
outgoing = s*w-s*diff(B, mu)-2*mu*B                                           # I = Omega sin(th) psi_th at infinity
assert ok(far(eta, w, outgoing)) and B.subs(mu, 1) == 0 and B.subs(mu, 0) == 0
wL = factor(solve(Eq(-s*Symbol('W'), s*Symbol('W')-s*diff(B, mu)-2*mu*B), Symbol('W'))[0])     # horizon side: I_L = -s w_L
assert ok(wL-s*(7-9*mu**2)/30)
amp = Rational(-1, 40)                                                        # x^2*(-1/10) X^2 log X with X = x/(2 rb)
wl = amp*wL                                                                   # coefficient of x^4 log x in w
# near-zone response: L psi = 2(x/4)^2 (1+X+X^2) s(4 mu w - s w')
G = expand(s*(4*mu*wl-s*diff(wl, mu)))
G2 = integrate(mu*G, (mu, 0, 1))/integrate(mu*s*mu, (mu, 0, 1))               # l=2 projection (weight mu = Theta_2/s)
h = -X**-2/4-X**-1/6-Rational(7, 36); assert ok(near(h)-(X**-2+X**-1+1))      # particular solution without r^3 growth
U = X**-3-Rational(3, 4)*X**-2; assert ok(near(U))                            # growing static solution, regular at the horizon
zeta1 = (Rational(1, 8)*4*G2)*h.subs(X, 1)                                     # (X^2/4) L = (1/8)(1+X+X^2) G2
# --- (2) order x^3 far field: s mu/rb + rb B1 + rb^2 C2 + rb^3 (C3 + D log rb)
B1 = Rational(7, 10)*mu-mu**3+Rational(3, 10)*mu**5
lead = far(s*mu/r+r*B1, Integer(0), Integer(0))+4*s*mu/r**3                    # frame dragging source 4 s mu omega_d, omega_d = 1/r^3
rhs = -expand(lead)/r; assert ok(diff(simplify(rhs), r))                       # everything below order r^1 cancels
D2 = solve(5*Symbol('D')*integrate(mu*s*mu, (mu, 0, 1))-integrate(mu*simplify(rhs), (mu, 0, 1)), Symbol('D'))[0]
zeta2 = Rational(1, 4)*D2*Rational(1, 8)*U.subs(X, 1)                          # eps rb^3 = x^3/4 (x/2X)^3
# --- power:  P = (3/2) int (1-w^2)(...) ;  log part = -(3/2) kappa int s^2 w_L - (4/5) zeta(horizon)
kappa = (67-6*pi**2)/18
quadratic = -Rational(3, 2)*kappa*integrate(expand(s**2*wl), (mu, 0, 1))
part = simplify(quadratic-Rational(4, 5)*zeta1); full = simplify(part-Rational(4, 5)*zeta2)
print('rotation term  w_L =', factor(wl), '* x^4 log x'); print('resonance D2 =', D2)
print('without the resonant term:', part, '=', N(part, 12)); print('with it:                  ', full, '=', N(full, 12))
assert simplify(full-(9-pi**2)/875) == 0 and simplify(part-(15-2*pi**2)/1750) == 0
