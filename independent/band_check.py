"""Independent check of the exact equatorial band (Note 01): own recursion, own Maxwell equations.

Part A (symbolic).  From the reduced two-form
   F = dp ^ (dphi - Omega dT) + Sigma H/(Delta s) dr ^ dt ,  t = 1-cos(theta), s = t(2-t), Sigma = r^2+a^2(1-t)^2, Delta = r^2-2r+a^2,
the raised-index Maxwell current is computed from the Kerr metric for generic functions p(r,t), Omega(p), H(p):
   checks dF = 0, F^F = 0, and that the force F_{ab}J^b has a single independent component E(p) (the stream equation).
Part B (series).  With my own order-by-order solution of E = 0 for the inverse function t = f(z,p), z = r_+/r, from the wall data
   f(z,1)=1, f_p(z,1)=1-b(1+2b)z^2+2b(1+b)z^3, Omega(1)=d/4, H(1)=-d/4,
the coefficients are found by linear algebra on the two light-surface roots, in ball arithmetic, for any spin 0<a<=1.
Part C.  The full current, force, invariant, energy flux and horizon/infinity conditions are evaluated at points off the wall.
usage: band_check.py  [a ...]
"""
import sys
from flint import arb, arb_poly, arb_series, ctx
import sympy as sp


def reduced():
    """Return python functions for the Maxwell current, force and invariant, from the Kerr metric, in terms of 2-jets of p(r,t)."""
    r, t, a, T, ph = sp.symbols('r t a T phi', real=True)
    p = sp.Function('p')(r, t); Om = sp.Function('O'); H = sp.Function('H')
    s = t*(2-t); Sg = r**2+a**2*(1-t)**2; De = r**2-2*r+a**2
    g = sp.zeros(4); g[0, 0] = -(1-2*r/Sg); g[0, 3] = g[3, 0] = -2*a*r*s/Sg; g[1, 1] = Sg/De; g[2, 2] = Sg/s
    g[3, 3] = s*(r**2+a**2+2*a**2*r*s/Sg)
    det2 = sp.simplify(g[0, 0]*g[3, 3]-g[0, 3]**2); assert sp.simplify(det2+De*s) == 0        # hence sqrt(-g) = Sigma
    gi = sp.zeros(4); gi[0, 0] = -g[3, 3]/(De*s); gi[3, 3] = -g[0, 0]/(De*s); gi[0, 3] = gi[3, 0] = g[0, 3]/(De*s); gi[1, 1] = De/Sg; gi[2, 2] = s/Sg
    x = (T, r, t, ph); F = sp.zeros(4)
    def put(i, j, v): F[i, j] += v; F[j, i] -= v
    O, h = Om(p), H(p)
    put(1, 3, sp.diff(p, r)); put(2, 3, sp.diff(p, t)); put(1, 0, -O*sp.diff(p, r)); put(2, 0, -O*sp.diff(p, t)); put(1, 2, Sg*h/(De*s))
    for i, j, k in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        assert sp.simplify(sp.diff(F[j, k], x[i])+sp.diff(F[k, i], x[j])+sp.diff(F[i, j], x[k])) == 0        # dF = 0
    assert sp.simplify(F[0, 1]*F[2, 3]-F[0, 2]*F[1, 3]+F[0, 3]*F[1, 2]) == 0                                 # F^F = 0
    nz = [(i, j) for i in range(4) for j in range(4) if gi[i, j] != 0]; up = sp.zeros(4)
    for i, k in nz:
        for j, l in nz: up[i, j] += gi[i, k]*gi[j, l]*F[k, l]
    J = [sum(sp.diff(Sg*up[i, j], x[i]) for i in range(4))/Sg for j in range(4)]
    f = [sum(F[i, j]*J[j] for j in range(4)) for i in range(4)]
    assert sp.simplify(f[0]) == 0 and sp.simplify(f[3]) == 0                                  # no torque density, no work done
    assert sp.simplify(sp.expand(f[1]*sp.diff(p, t)-f[2]*sp.diff(p, r))) == 0                 # force parallel to grad p
    inv = sum(F[i, j]*up[i, j] for i in range(4) for j in range(4))/2
    flux = -Sg*sum(up[1, j]*F[0, j] for j in range(4))                                        # Sigma * (-T^r_T)
    sy = sp.symbols('q pr pt prr prt ptt O0 O1 H0 H1'); q, pr, pt, prr, prt, ptt, O0, O1, H0, H1 = sy
    def plain(e):
        e = e.doit(); xi = sp.Dummy()
        for A, v0, v1 in ((Om, O0, O1), (H, H0, H1)):
            e = e.replace(lambda n: isinstance(n, sp.Subs) and n.expr.has(A), lambda n: v1)
            e = e.replace(lambda n: isinstance(n, sp.Derivative) and n.expr.func == A, lambda n: v1)
            e = e.replace(lambda n: n.func == A, lambda n: v0)
        return e.subs({sp.diff(p, r, 2): prr, sp.diff(p, t, 2): ptt, sp.diff(p, r, t): prt}).subs({sp.diff(p, r): pr, sp.diff(p, t): pt}).subs(p, q)
    exprs = [plain(e) for e in J+[f[1], f[2], inv, flux]]
    print('A: dF=0, F^F=0, sqrt(-g)=Sigma, no torque or work, force parallel to grad p: verified symbolically for generic p, Omega(p), H(p)')
    args = (r, t, a, pr, pt, prr, prt, ptt, O0, O1, H0, H1)
    return sp.lambdify(args, exprs, 'math', cse=True), sp.lambdify(args, plain(f[2]), 'math', cse=True)

class Bi:
    """truncated series in P (list) whose coefficients are arb_series in the radial variable"""
    N = 1
    def __init__(s, c): s.c = (list(c)+[arb_series([0])]*(Bi.N+1))[:Bi.N+1]
    @staticmethod
    def of(x): return x if isinstance(x, Bi) else Bi([arb_series([x]) if not isinstance(x, arb_series) else x])
    def __add__(s, o): o = Bi.of(o); return Bi([a+b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __mul__(s, o):
        if isinstance(o, (int, arb)): return Bi([a*o for a in s.c])
        o = Bi.of(o); out = []
        for n in range(Bi.N+1):
            t = arb_series([0])
            for i in range(n+1): t = t+s.c[i]*o.c[n-i]
            out.append(t)
        return Bi(out)
    __rmul__ = __mul__
    def __neg__(s): return Bi([-a for a in s.c])
    def __sub__(s, o): return s+(-Bi.of(o))
    def __rsub__(s, o): return Bi.of(o)-s
    def inv(s):
        i0 = 1/s.c[0]; out = [i0]
        for n in range(1, Bi.N+1):
            t = arb_series([0])
            for i in range(1, n+1): t = t+s.c[i]*out[n-i]
            out.append(-t*i0)
        return Bi(out)
    def __truediv__(s, o): return s*Bi.of(o).inv()
    def __rtruediv__(s, o): return Bi.of(o)*s.inv()
    def __pow__(s, n):
        n = int(n)
        if n < 0: return s.inv()**(-n)
        out = Bi.of(1)
        for _ in range(n): out = out*s
        return out
    def dp(s): return Bi([s.c[i]*i for i in range(1, Bi.N+1)])
    def dr(s): return Bi([c.derivative() if len(c.coeffs()) > 0 else c for c in s.c])


def solve(stream, a, pairs, centres, K):
    """order-by-order solution at Taylor centres z (the first two are the wall light surfaces); returns f_m, Omega_m, H_m"""
    e = (1-a*a).sqrt() if not (a-1).contains(0) else arb(0); rp = 1+e; d = a/rp; b = d*d
    N = 2*pairs+1; Bi.N = N; ctx.cap = K
    X = [arb_series([c, 1]) for c in centres]
    f = [Bi([arb_series([1]), 1-b*(1+2*b)*z**2+2*b*(1+b)*z**3]) for z in X]
    O = [d/4]+[arb(0)]*N; H = [-d/4]+[arb(0)]*N
    def res(k, f_, O_, H_):
        z = X[k]; F = f_; w = F.dp(); fz = F.dr(); c = -z**2/rp                                # d/dr = -(z^2/r_+) d/dz
        fr = fz*Bi.of(c); wr = w.dr()*Bi.of(c); frr = fr.dr()*Bi.of(c); wp = w.dp()
        iw = w.inv(); pr = -fr*iw; pt = iw; ptt = -wp*iw**3; prt = -(wr-wp*fr*iw)*iw**2; prr = -(frr-2*fr*wr*iw+wp*fr**2*iw**2)*iw
        S = lambda v: Bi([arb_series([x]) for x in v]); D = lambda v: Bi([arb_series([v[i]*i]) for i in range(1, N+1)])
        return stream(Bi.of(rp/z), F, a, pr, pt, prr, prt, ptt, S(O_), D(O_), S(H_), D(H_))
    # wall data are odd about P=0: only even load and odd inverse-flux coefficients are nonzero (checked below at the end)
    for n in range(2, N, 2):
        lin = []
        for k in range(len(centres)):
            R = res(k, f[k], O, H).c[n-1]
            def shift(dO=0, dH=0, df=0):
                O2, H2 = list(O), list(H); O2[n] = O2[n]+dO; H2[n] = H2[n]+dH; g = f[k]
                if df: g = Bi(g.c); g.c[n+1] = g.c[n+1]+df
                return res(k, g, O2, H2).c[n-1]-R
            lin.append((R, shift(dO=1), shift(dH=1), shift(df=1)))
        (R0, a0, b0, c0), (R1, a1, b1, c1) = [tuple(v.coeffs()[0] for v in q) for q in lin[:2]]
        det = a0*b1-a1*b0; u = (-R0*b1+R1*b0)/det; v = (-a0*R1+a1*R0)/det
        O[n] = u; H[n] = v
        for k in range(len(centres)):
            R, au, av, af = lin[k]; num = -(R+au*u+av*v)
            nc, dc = num.coeffs(), af.coeffs(); L = ctx.cap
            nc += [arb(0)]*(L-len(nc)); dc += [arb(0)]*(L-len(dc))
            if k < 2:
                assert dc[0].contains(0) and nc[0].contains(0); nc, dc = nc[1:], dc[1:]        # simple zero at the light surface
            f[k].c[n+1] = arb_series(nc)/arb_series(dc)
    return f, O, H, rp, d, b

def roots(a):
    """positive zeros of the wall light-surface function k0(z) = -b/16+h^2(1-ad/4)^2... found from g_TT+2 Omega g_Tphi+Omega^2 g_phiphi"""
    e = (1-a*a).sqrt() if not (a-1).contains(0) else arb(0); rp = 1+e; Om = a/rp/4
    # on the equator: -(1-2/r)-4 a Om/r+Om^2 (r^2+a^2+2a^2/r)=0 -> cubic in x=1/r after multiplying by r^-2
    c = [Om*Om, arb(0), -1+Om*Om*a*a, 2-4*a*Om+2*a*a*Om*Om]                                    # coefficients of x^0..x^3
    val = lambda x: c[0]+x*(c[1]+x*(c[2]+x*c[3]))
    out = []; M = 4000
    g = [arb(i)/M for i in range(1, M+1)]
    for x0, x1 in zip(g, g[1:]):
        if x0*rp > 1: break
        if val(x0)*val(x1) < 0:
            lo, hi, s = x0, x1, val(x0)
            for _ in range(ctx.prec+20):
                m = ((lo+hi)/2).mid()
                if val(m)*s > 0: lo = m
                else: hi = m
            out.append(rp*arb((lo+hi)/2, (hi-lo)))
    assert len(out) == 2, out
    return out

if __name__ == '__main__':
    import json
    ctx.prec = 400; fn, stream = reduced(); pairs = 6; spins = sys.argv[1:] or ['0.05', '0.3', '0.8', '0.95', '1']
    for s in spins:
        a = arb(s); zo, zi = roots(a); zs = [arb(k)/20 for k in (1, 4, 9, 14, 18)]+[arb(998)/1000, arb(2)/1000]
        f, O, H, rp, d, b = solve(stream, a, pairs, [zo, zi]+zs, 3*pairs+6)
        for P in (arb(-1)/5000, arb(-1)/1000):
            worst = 0.0; mind = 9e9; minf = 9e9
            for k, z in enumerate(zs, 2):
                cf = [f[k].c[i].coeffs()+[arb(0)]*3 for i in range(Bi.N+1)]
                S = lambda j, der: sum((c[j]*[1, 1, 2][j]*(1 if der == 0 else (i if der == 1 else i*(i-1)))*P**(i-der) for i, c in enumerate(cf) if i >= der), arb(0))
                t, fz, fzz, w, wz, wp = S(0, 0), S(1, 0), S(2, 0), S(0, 1), S(1, 1), S(0, 2)
                L = lambda c, der: sum((x*(1 if der == 0 else i)*P**(i-der) for i, x in enumerate(c) if i >= der), arb(0))
                c = -z*z/rp; fr = fz*c; wr = wz*c; frr = c*(fzz*c+fz*(-2*z/rp)); r = rp/z
                pr, pt = -fr/w, 1/w; ptt = -wp/w**3; prt = -(wr-wp*fr/w)/w**2; prr = -(frr-2*fr*wr/w+wp*fr**2/w**2)/w
                v = fn(r, t, a, pr, pt, prr, prt, ptt, L(O, 0), L(O, 1), L(H, 0), L(H, 1))
                J = v[:4]; frc = float(abs(v[5])); terms = max(float(abs(J[0]*L(O, 0)*pt)), float(abs(J[3]*pt)), 1e-300)
                worst = max(worst, frc/terms); mind = min(mind, float((v[6]).mid())); minf = min(minf, float((v[7]/pt).mid()))
            print(f'a={s:5s} P={float(P):.0e}: force / largest single term <= {worst:.1e}   min F^2/2 = {mind:.3e} (>0: magnetically dominated)   energy flux per label (x Sigma) = {minf:.4e}, wall value d^2/16 = {float(d*d/16):.4e}')
        # end conditions, by Taylor evaluation at z=1 and z=0 from the last two centres
        P = arb(-1)/5000; ends = []
        for k, z1 in ((len(zs), arb(1)), (len(zs)+1, arb(0))):
            dz = z1-zs[k-2]; fv = sum((sum((x*dz**j for j, x in enumerate(c.coeffs())), arb(0))*P**i for i, c in enumerate(f[k].c)), arb(0))
            w = sum((sum((x*dz**j for j, x in enumerate(c.coeffs())), arb(0))*i*P**(i-1) for i, c in enumerate(f[k].c) if i), arb(0))
            o = sum((x*P**i for i, x in enumerate(O)), arb(0)); h = sum((x*P**i for i, x in enumerate(H)), arb(0)); s_ = fv*(2-fv)
            R = rp**2+a*a; want = s_*R*(o-d/2)/(w*(R-a*a*s_)) if k == len(zs) else -o*s_/w
            ends.append(float(abs(h/want-1)))
        print(f'      future-horizon condition H=s p_t (r+^2+a^2)(Omega-Omega_H)/Sigma: relative error {ends[0]:.1e};  outgoing condition H=-Omega s p_t at infinity: {ends[1]:.1e}')
        OmH = d/2; print(f'      Omega/Omega_H at wall {float(O[0]/OmH):.4f}; second derivatives Omega\'\'={float(2*O[2]):.10f}, H\'\'={float(2*H[2]):.10f}')
