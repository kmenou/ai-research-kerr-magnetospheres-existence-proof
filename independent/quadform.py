"""Independent derivation of the quadratic form Q_+ of the central inequality, compared entrywise with the C++.

The density p*T/alpha, T=(K R/q - p L^2 q)/2, is differentiated twice in (D, q, D', q_o, q_i) by a small
second-order automatic-differentiation class.  D enters only through t(D), with D = log(t/(2-t))/2 + beta(1-t).
All other definitions are typed from the manuscript (sections "Two contour pairs" and "An energy ...").
"""
import sys, os, subprocess, random, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trial import *
from maxwell import open_chart, field_at
N = 5
class J2:
    """value, gradient, Hessian in five variables (complex balls)"""
    def __init__(s, c, g=None, h=None):
        s.c = acb(c); s.g = g or [acb(0)]*N; s.h = h or [[acb(0)]*N for _ in range(N)]
    @staticmethod
    def var(c, i): x = J2(c); x.g = [acb(int(k == i)) for k in range(N)]; return x
    def __add__(a, b): b = b if isinstance(b, J2) else J2(b); return J2(a.c+b.c, [x+y for x, y in zip(a.g, b.g)], [[x+y for x, y in zip(r, s)] for r, s in zip(a.h, b.h)])
    __radd__ = __add__
    def __neg__(a): return a*(-1)
    def __sub__(a, b): return a+(b if isinstance(b, J2) else J2(b))*(-1)
    def __rsub__(a, b): return (a*(-1))+b
    def __mul__(a, b):
        if not isinstance(b, J2): b = acb(b); return J2(a.c*b, [x*b for x in a.g], [[x*b for x in r] for r in a.h])
        return J2(a.c*b.c, [a.c*b.g[i]+b.c*a.g[i] for i in range(N)], [[a.c*b.h[i][j]+b.c*a.h[i][j]+a.g[i]*b.g[j]+a.g[j]*b.g[i] for j in range(N)] for i in range(N)])
    __rmul__ = __mul__
    def fun(a, f, f1, f2): return J2(f, [f1*x for x in a.g], [[f1*a.h[i][j]+f2*a.g[i]*a.g[j] for j in range(N)] for i in range(N)])
    def inv(a): c = 1/a.c; return a.fun(c, -c*c, 2*c**3)
    def __truediv__(a, b): return a*b.inv() if isinstance(b, J2) else a*(1/acb(b))
    def __rtruediv__(a, b): return a.inv()*b
def end_slope(z, y, b, k, beta):
    """q at an end of the radial interval from the value and y-derivative of U"""
    F = 1+k*z[0]; t = y*y*F; tp = F+y*k*z[1]/2; s = t*(2-t); return y*y*tp/s*(1-beta*s)
ROWS = {3: {Fr(15, 16): ('1.55', '2', '2.65', '2.05'), Fr(27, 16): ('2.75', '1.10', '2.35', '-.30')}}
def Qplus(fld, xi, tau, y, j, rows, floor, diag, extra, comparison=None, near=None):
    """returns the 5x5 matrix of Q_+ - pAW(floor|P|^2 + U^2 E^T T_E E) in the scaled variables of the code, /(pAW)"""
    I = acb(0, 1); b = fld.b; d = b.sqrt(); e = (1-b)/(1+b); a = 2*d/(1+b); rp = 1+e; k = b if not fld.physical else arb(1)
    p = y*y
    tr = e*xi.sinh(); H = (tr*tr-j*j)/(tr*tr+j*j); trp = e*xi.cosh(); Hp = 4*tr*trp*j*j/(tr*tr+j*j)**2
    zeta = acb(xi, tau*H); J = acb(1, tau*Hp); kj, wj = comparison or (j, Fr(5, 4)); kj = q(kj) if isinstance(kj, Fr) else kj
    Hk = (tr*tr-kj*kj)/(tr*tr+kj*kj); Hkp = 4*tr*trp*kj*kj/(tr*tr+kj*kj)**2; g = q(wj)*(1-Hk*Hk); gp = -2*q(wj)*Hk*Hkp
    phi = (-2*I*tau*g).exp(); phip = -2*I*tau*gp*phi
    r = 1+e*zeta.cosh(); R = r*r+a*a; al = e*zeta.sinh()/R; be = a*a/R; z = 2*rp/R; rz = e*zeta.sinh(); bep = -a*a*2*r*rz/R**2
    v = (rp/r).root(8); U = fld.jets(v, acb(y)); s8 = fld.t.s
    X2 = v**(2*s8); V = U['V']; F = 1+k*(U['u'][0]+X2*V[0, 0]); Fy = k*(U['u'][1]+X2*V[0, 1])
    Fv = k*(2*s8*v**(2*s8-1)*V[0, 0]+X2*V[1, 0]); vz = -v/s8*rz/r                       # dv/dzeta
    t = p*F; tp = F+y*Fy/2; s = t*(2-t); h = 1-be*s; S = s/p; qq = h*tp/S
    tz = p*Fv*vz; Dz = tz*(h/s)+bep*(1-t)                                               # D' at fixed label
    qo, qi = end_slope([x.real for x in U['u']], y, b, k, arb(0)), end_slope([x.real for x in U['end']], y, b, k, a*a/(rp*rp+a*a))
    # density as a function of (D,q,D',qo,qi)
    f1 = s/h; f2 = 2*(1-t)/h**2*f1
    D = J2.var(0, 0); T = D.fun(t, f1, f2); Q = J2.var(qq, 1); DZ = J2.var(Dz, 2); Qo = J2.var(qo, 3); Qi = J2.var(qi, 4)
    lam = 1/(2*(Qo+Qi)); O = lam*Qo; Om = d*O; L = d*lam
    s_ = T*(2-T); h_ = 1-be*s_; S_ = s_/p; G = S_/(h_*h_); C = DZ-bep*(1-T); RR = 1+p*(G*C*C); mu = z/2-O; c = 1-a*(s_*Om)
    K = al*al*(c*c)/S_-b*p*(mu*mu)
    f = ((K*RR)/Q-p*(L*L*Q))*(p/(2*al))
    A = [[f.h[i][k_] for k_ in range(3)] for i in range(3)]; B = [[f.h[i][3+k_] for k_ in range(2)] for i in range(3)]
    Lc = L.c; Cm = [-(p*Lc)**2/al*(1-z)/qo, -(p*Lc)**2/al*z/qi]
    P = [[phi, 0, 0], [0, phi, 0], [phip/J, 0, phi*J.conjugate()/J]]
    M = [[acb(0)]*5 for _ in range(5)]
    for i in range(3):
        for k_ in range(3): M[i][k_] = J*sum((P[m][i]*A[m][k_] for m in range(3)), acb(0))
        for k_ in range(2): M[i][3+k_] = J*sum((P[m][i]*B[m][k_] for m in range(3)), acb(0))-(J*B[i][k_]).conjugate()
    for k_ in range(2): M[3+k_][3+k_] = J*Cm[k_]
    Qm = [[(M[i][k_]-M[k_][i].conjugate())*I/(4*tau) for k_ in range(5)] for i in range(5)]
    # tilt: p^2 b d/dxi [ alpha_r (a0+a1 z_r)/(1+2.3p) ] etc. at real radius xi
    x_ = xi; rr = 1+e*x_.cosh(); Rr = rr*rr+a*a; ar = e*x_.sinh()/Rr; zr = 2*rp/Rr; rrp = e*x_.sinh()
    arp = e*x_.cosh()/Rr-ar*2*rr*rrp/Rr; zrp = -zr*2*rr*rrp/Rr
    # tilt: [P0(z) + p P1(z)/(1+Bp)]/(1+Bp), B = 2.3 (outer), 4 (inner); derivative in xi of alpha_r times it
    def tilt(P0, P1, B):
        den = 1+B*p; cs = [arb(w) for w in P0]
        for n_, w in enumerate(P1): cs[n_] = cs[n_]+p*arb(w)/den
        val = sum((w*zr**n_ for n_, w in enumerate(cs)), arb(0)); dv = sum((n_*w*zr**(n_-1) for n_, w in enumerate(cs) if n_), arb(0))
        return (arp*val+ar*zrp*dv)/den
    Qm[3][3] += p*p*b*tilt(*rows['o'], arb('2.3')); Qm[4][4] -= p*p*b*tilt(*rows['i'], arb(4))
    # weights
    Ab = abs(al); W = abs(zeta.coth()); gam2 = Ab**2+b*p/16; gam = gam2.sqrt(); Z = Ab/gam; Uu = d*y/gam
    RE = [(1-Z*Z)*(1-z.real), (1-Z*Z)*z.real]; TE = [arb(diag)*(1-zr)+arb(extra)*gam2, arb(diag)*zr+arb(extra)*gam2]
    # change of variables (P,Ehat)->(u,v,u',E): v = Z P1 + R_E.E, u' = Z P2/y, E_n = Ehat_n/U, E_l = Ehat_l/(U gamma)
    n = 1 if (near(float((-xi).exp()), float(e)) if near else float((-xi).exp()) > .26) else 0
    sc = [1/Uu if k_ == n else 1/(Uu*gam) for k_ in range(2)]
    Sm = [[acb(0)]*5 for _ in range(5)]
    Sm[0][0] = acb(1); Sm[1][1] = acb(Z); Sm[2][2] = acb(Z/y)
    for k_ in range(2): Sm[1][3+k_] = acb(RE[k_]*sc[k_]); Sm[3+k_][3+k_] = acb(sc[k_])
    QS = [[sum((Qm[i][m]*Sm[m][k_] for m in range(5)), acb(0)) for k_ in range(5)] for i in range(5)]
    out = [[sum((Sm[m][i].conjugate()*QS[m][k_] for m in range(5)), acb(0))/(p*Ab*W) for k_ in range(5)] for i in range(5)]
    for i in range(3): out[i][i] -= arb(floor)
    for k_ in range(2): out[3+k_][3+k_] -= Uu**2*TE[k_]*sc[k_]**2
    return out, dict(D=0, K=K.c, q=qq)
def pivots(M):
    """LDL pivots with the imaginary part of the last off-diagonal entry dropped after three steps (real slopes)"""
    M = [[complex(float(x.real), float(x.imag)) for x in r] for r in M]; piv = []
    for k in range(5):
        dd = M[k][k].real; piv.append(dd)
        for i in range(k+1, 5):
            for j in range(i, 5): M[i][j] -= M[k][i].conjugate()*M[k][j]/dd
        if k == 2: M[3][4] = complex(M[3][4].real, 0)
    return piv
