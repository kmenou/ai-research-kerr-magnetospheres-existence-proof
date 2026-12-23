#!/usr/bin/env python3
"""Exact check of the reduction from Maxwell's equations to the inverse action (Section "From Maxwell's equations" of the paper).

Everything starts from the Kerr metric in Boyer-Lindquist form with t = 1-cos(theta); no formula is taken from the proof code.  Each identity
is between rational functions.  It is evaluated in exact rational arithmetic at random points, with random polynomials for the flux, the
rotation law and the current, so a false identity would be missed only by an accident of measure zero.
"""
import random, sympy as sp
Q = sp.Rational; rnd = random.Random(7); num = lambda lo=1, hi=60: Q(rnd.randint(lo, hi), rnd.randint(7, 40))
r, t, x, a, O = sp.symbols('r t x a O'); count = {}
def same(u, v, what): assert sp.nsimplify(u-v) == 0, (what, u, v); count[what] = count.get(what, 0)+1
R = r**2+a**2; s = t*(2-t); Sg = R-a**2*s; De = r**2-2*r+a**2
g = sp.zeros(4); g[0, 0] = -(1-2*r/Sg); g[0, 3] = g[3, 0] = -2*a*r*s/Sg; g[3, 3] = s*(R+2*r*a**2*s/Sg); g[1, 1] = Sg/De; g[2, 2] = Sg/s
gi = sp.zeros(4)                                       # Carter form of the inverse metric, coordinates (T, r, t, phi)
for i, j, v in ((0, 0, s*a**2-R**2/De), (0, 3, a-a*R/De), (3, 0, a-a*R/De), (3, 3, 1/s-a**2/De), (1, 1, De), (2, 2, s)): gi[i, j] = v/Sg
kap = lambda o: (De*(1-a*s*o)**2-s*(a-R*o)**2)/Sg
for trial in range(4):
    sb = num(1, 6)/9; av = 2*sb/(1+sb**2); ev = (1-sb**2)/(1+sb**2); at = {a: av, r: 1+ev+num(), t: Q(rnd.randint(1, 19), 20), O: num()}; ex = lambda y: sp.sympify(y).subs(at)
    # 1. metric
    assert (g.subs(at)*gi.subs(at)) == sp.eye(4); same(-g.subs(at).det(), ex(Sg)**2, 'volume density is Sigma')
    same(ex(gi[3, 3]-2*O*gi[0, 3]+O**2*gi[0, 0]), ex(kap(O)/(De*s)), '|dphi-Omega dT|^2 = kappa/(Delta s)')
    # 2, 3. F = dp^(dphi-Omega dT) + tau dr^dt with random p(r,t), Omega(p), H(p)
    P = sum(num()*(r-3)**i*t**(j+1)/9**i for i in range(3) for j in range(3)); Om = num()/40+num()*x/900+num()*x**2/9**5; H = -num()*x/30-num()*x**2/9**4
    def field(tau):
        F = sp.zeros(4); o = Om.subs(x, P)
        for i, j, v in ((1, 3, P.diff(r)), (2, 3, P.diff(t)), (1, 0, -o*P.diff(r)), (2, 0, -o*P.diff(t)), (1, 2, tau)): F[i, j] += v; F[j, i] -= v
        Fu = gi*F*gi.T; J = [sum(sp.diff(Sg*Fu[i, k], y) for k, y in ((1, r), (2, t)))/Sg for i in range(4)]
        return F, [sum(F[i, k]*J[k] for k in range(4)) for i in range(4)]
    h = num()*r+num()*t**2+num()                       # an arbitrary toroidal function, not a function of p
    F, f = field(Sg*h/(De*s)); same(abs(ex(f[3]*Sg)), abs(ex(P.diff(r)*h.diff(t)-P.diff(t)*h.diff(r))), 'toroidal force is the Jacobian of (p, H)')
    F, f = field(Sg*H.subs(x, P)/(De*s)); same(ex(f[3]), 0, 'no toroidal force when H = H(p)'); same(ex(f[0]), 0, 'no energy exchange when H = H(p)')
    y, z = sp.symbols('y z'); L = (kap(Om)*(De*y**2+s*z**2)-Sg*H**2)/(2*De*s); jet = {x: P, y: P.diff(r), z: P.diff(t)}
    E = L.diff(x).subs(jet)-L.diff(y).subs(jet).diff(r)-L.diff(z).subs(jet).diff(t); sign = sp.sign(ex(f[1]*P.diff(r)*E))
    for i, w in ((1, r), (2, t)): same(ex(f[i]*Sg), sign*ex(P.diff(w)*E), 'poloidal force is the Euler-Lagrange expression times dp')
    # 4. inversion at a point: u = exp(zeta) rational
    u = 1+num(); ch, sh = (u+1/u)/2, (u-1/u)/2; rv = 1+ev*ch; Rv = rv**2+av**2; al = ev*sh/Rv; be = av**2/Rv; b = sb**2; d = sb; p = Q(rnd.randint(1, 19), 20); S = num()/60+Q(1, 2)
    q, C, qo, qi, o = num(), num(), num(), num(), num(); ss = p*S; h = 1-be*ss; lam = 1/(2*(qo+qi)); Lc = d*lam; zz = 2*(1+ev)/Rv; mu = zz/2-o; c = 1-av*ss*d*o; Dv = rv**2-2*rv+av**2
    same(Dv, (al*Rv)**2, 'Delta = alpha^2 R^2'); same(ev*sh, al*Rv, 'dr = alpha R dzeta'); same(av-Rv*d*o, Rv*d*mu, 'a - R Omega = R d mu'); same(Rv-av**2*ss, Rv*h, 'Sigma = R h')
    tx = sp.Symbol('tx'); tv = Q(2, 7); same(sp.diff(sp.log(tx/(2-tx))/2+be*(1-tx), tx).subs(tx, tv), (1-be*tv*(2-tv))/(tv*(2-tv)), 'dD/dt = h/s')
    K = al**2*c**2/S-b*p*mu**2; RR = 1+p*S*C**2/h**2; tp = q*S/h; tz = ss*C/h; kv = (Dv*c**2-ss*(av-Rv*d*o)**2)/(Rv*h); same(kv, Rv*S*K/h, 'kappa = R S K/h')
    dens = tp/(2*Dv*ss)*(kv*(tz**2+ss)/tp**2-Rv*h*(p*Lc)**2)*al*Rv*p; same(dens, p/(2*al)*(K*RR/q-p*Lc**2*q), 'inverse action density')
    # 5. ends: coefficient of dr^dt in regular coordinates is (+-p_t (a-R Omega)+Sigma H/s)/Delta, with p_t = h/(q S); H = -p L, Omega = d lambda q_o
    Hp = -p*Lc; same(h/(qi*S)*Rv*(d/2-d*lam*qo)+Rv*h*Hp/ss, 0, 'future horizon condition'); same(d*lam*qo/(qo*S)+Hp/ss, 0, 'outgoing condition')
    # 6. invariant
    same(kv*(tz**2+ss)/tp**2/(Rv*h*Dv*ss)+(p*Lc)**2/(Dv*ss), (K*RR+p*Lc**2*q**2)/al**2/(Rv**2*S*q**2), 'half of F_ab F^ab')
    # 7. the strong equation: E = Gamma_0-(d_l+1)Gamma_1-(d_zeta-chi) dT/dD' of the inverse action equals S/sigma for the direct stream numerator S
    p, u, tt, qq, Dz = sp.symbols('p u tt qq Dz'); T = p*(1+(p-1)*(num()/90+num()*p/400+(num()/60+num()*p/300)*(u+1/u)/(1+u**2)))    # any function increasing in p
    sh, ch = (u-1/u)/2, (u+1/u)/2; rr = 1+ev*ch; R7 = rr**2+av**2; A7 = ev*sh/R7; b7 = av**2/R7; dz = lambda y: u*sp.diff(y, u)
    Qo, Qi = 1+num()*p/300, 1+num()*p/300+num()*p**2/900; la = 1/(2*(Qo+Qi)); s7 = tt*(2-tt); S7 = s7/p; h7 = 1-b7*s7
    C7 = Dz-dz(b7)*(1-tt); K7 = A7**2*(1-av*s7*d*la*Qo)**2/S7-b*p*((1+ev)/R7-la*Qo)**2; T7 = (K7*(1+p*S7*C7**2/h7**2)/qq-p*(d*la)**2*qq)/2
    q7 = p*sp.diff(T, p)*(1-b7*T*(2-T))/(T*(2-T)); D7 = dz(T)*(1-b7*T*(2-T))/(T*(2-T))+dz(b7)*(1-T); on = {tt: T, qq: q7, Dz: D7}
    pt = {p: Q(rnd.randint(2, 18), 20), u: 1+num()/6}; val = lambda y: sp.sympify(y).subs(pt)
    G0, G1, G2 = (sp.diff(T7, tt)*s7/h7).subs(on), sp.diff(T7, qq).subs(on), sp.diff(T7, Dz).subs(on)
    strong = val(G0)-val(p*sp.diff(G1, p))-val(G1)-val(dz(G2))+val(dz(A7)/A7*G2)
    xz = -ev*sh/rr**2; dt = lambda y: sp.diff(y, p)/sp.diff(T, p); dx = lambda y: (dz(y)-dz(T)/sp.diff(T, p)*sp.diff(y, p))/xz          # x = 1/r
    X, tv, w = sp.symbols('X tv w'); ro = 1+av**2*X**2; si = ro-av**2*X**2*tv*(2-tv); Dc = X**2*(ro-2*X); k7 = (Dc*(1-av*tv*(2-tv)*w)**2-tv*(2-tv)*(av*X**2-ro*w)**2)/si
    O7, H7 = d*la*Qo, -p*d*la; jt = {X: 1/rr, tv: T, w: O7}; v = lambda y: val(sp.sympify(y).subs(jt)); px, py = dx(p), dt(p); sv = val(T*(2-T))
    direct = v(k7)*(v(Dc)*val(dx(px))+sv*val(dt(py)))+v(Dc)*v(sp.diff(k7, X))*val(px)+sv*v(sp.diff(k7, tv))*val(py) \
        +v(sp.diff(k7, w))*val(sp.diff(O7, p))*(v(Dc)*val(px)**2+sv*val(py)**2)/2+v(si)*val(H7*sp.diff(H7, p))
    same(strong, direct/v(si), 'inverse equation = direct stream equation / sigma')
for k, v in count.items(): print(f'ok {v:2}  {k}')
print('All reduction identities hold')
