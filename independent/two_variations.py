#!/usr/bin/env python3
"""Sample the pointwise estimate for two variations of the flux (Lemma "Two variations" and its versions for the other bands).

The lemma bounds the second derivative of the gradient pi = grad_{D,q,yD'} T / gamma^2 at the trial field, applied to two increments
X = (u,v,w,E_o,E_i) and T:
        |pi_XT| <= K1 l_X a_T + K2 Y^2 k_T a_X          (the term with k_V is absent, since here V = 0)
The text obtains it from tables of partial derivatives, by a chain of estimates.  Here the third derivatives of the density itself
are computed, by truncated Taylor arithmetic, on the deformed contours, for both choices of the gradient (with and without the null
Lagrangian).  At fixed T the right side without |v| is a weighted sum of moduli of the coordinates (u, v-R_E.E, w, E_o, E_i), so the
worst X is one of five vectors; the script tries these, the corresponding ones for T, and random complex increments.
Also tested: Z b_X <= c l_X and Z Y a_X <= 2.1 l_X, where b_X = |u|+|v|+|w|+p(|E_o|+|E_i|), with 4bp in place of p on the slow charts.
This is a sampling test: it can expose an error, it proves nothing.

Usage: two_variations.py ROOT CHART [seed] [spins] [points per spin]       exit 1 if an estimate fails
"""
import sys, os, itertools, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quadform import *
from specs import SPEC
# K1, K2 and c, typed from the text of each band
CONST = {'3': (16500, 180, 3.2), '4': (38000, 220, 2.83), '5': (1e5, 282, 2.6), '10': (215000, 328, 2.6), '14': (33000, 144, 2.5), '6': (20000, 180, 4.85)}
for c_ in 'ABCDEFGHIT': CONST[c_] = (12000, 180, 1.82)
NV = 5
IDX = [m for m in itertools.product(range(4), repeat=NV) if sum(m) <= 3]; POS = {m: i for i, m in enumerate(IDX)}
PAIRS = [(POS[a], POS[b], POS[tuple(x+y for x, y in zip(a, b))]) for a in IDX for b in IDX if sum(a)+sum(b) <= 3]
class T5:
    """Taylor polynomial of degree three in (D, q, yD', q_o, q_i), vectorised over sample points"""
    __array_ufunc__ = None
    def __init__(s, c): s.c = c
    @staticmethod
    def const(v): c = np.zeros((len(IDX), len(v)), complex); c[0] = v; return T5(c)
    @staticmethod
    def var(v, i): x = T5.const(v); x.c[POS[tuple(int(j == i) for j in range(NV))]] = 1; return x
    def lift(s, o): return o if isinstance(o, T5) else T5.const(np.broadcast_to(np.asarray(o, complex), s.c.shape[1:]).copy())
    def __add__(s, o): return T5(s.c+s.lift(o).c)
    __radd__ = __add__
    def __neg__(s): return T5(-s.c)
    def __sub__(s, o): return T5(s.c-s.lift(o).c)
    def __rsub__(s, o): return T5(s.lift(o).c-s.c)
    def __mul__(s, o):
        if not isinstance(o, T5): return T5(s.c*np.asarray(o))
        r = np.zeros_like(s.c)
        for i, j, k in PAIRS: r[k] += s.c[i]*o.c[j]
        return T5(r)
    __rmul__ = __mul__
    def inv(s):
        w = s*(1/s.c[0]); w.c[0] = 0
        return (1-w+w*w-w*w*w)*(1/s.c[0])
    def __truediv__(s, o): return s*o.inv() if isinstance(o, T5) else s*(1/np.asarray(o))
    def __rtruediv__(s, o): return s.lift(o)*s.inv()

if __name__ == '__main__':
    root, chart = sys.argv[1:3]; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    nspin = int(sys.argv[4]) if len(sys.argv) > 4 else 2; npt = int(sys.argv[5]) if len(sys.argv) > 5 else 150
    sp = SPEC.get(chart) or SPEC['A']; K1, K2, cb = CONST[chart]
    ctx.prec = 512; T = open_chart(root, chart); ctx.prec = int(1.3*T.m)+400
    rng = random.Random(f'variations-{seed}-{chart}'); npan = len(T.deg); rec = []
    for _ in range(nspin):
        spin = Fr(rng.choice([-1024, 1024, rng.randrange(-1024, 1025)]), 1024) if chart != 'T' else Fr(rng.randrange(1, 1025), 1024)
        f = field_at(T, chart, spin); b = f.b; d = b.sqrt(); e = (1-b)/(1+b); a = 2*d/(1+b); rp = 1+e; k = b if not f.physical else arb(1)
        for _ in range(npt):
            i = rng.choice(list(range(npan))+[npan-1]*4+[npan-2]*2); lo, hi = T.edges[i], T.edges[i+1]
            y = q(lo+(hi-lo)*Fr(rng.randrange(1, 1025), 1024)); p = y*y
            top = int(1000*(6-math.log(float(y*d)))); xi = q(Fr(rng.randrange(0, top), 1000))*(1 if rng.random() < .8 else arb('.05'))
            tau = q(Fr(3, 64)+(sp['tmax']-Fr(3, 64))*Fr(rng.randrange(0, 65), 64)); j = q(rng.choice(list(sp['rows'])))
            tr = e*xi.sinh(); zeta = acb(xi, tau*(tr*tr-j*j)/(tr*tr+j*j))
            r = 1+e*zeta.cosh(); R = r*r+a*a; rz = e*zeta.sinh(); al = rz/R; be = a*a/R; bep = -a*a*2*r*rz/R**2; z = 2*rp/R; v = (rp/r).root(8)
            s8 = f.t.s; U = f.jets(v, acb(y)); X2 = v**(2*s8); V = U['V']; F = 1+k*(U['u'][0]+X2*V[0, 0]); Fy = k*(U['u'][1]+X2*V[0, 1])
            Fv = k*(2*s8*v**(2*s8-1)*V[0, 0]+X2*V[1, 0]); t = p*F; tp = F+y*Fy/2; s = t*(2-t); h = 1-be*s; qq = h*tp/(s/p)
            C = p*Fv*(-v/s8*rz/r)*(h/s)                                      # C = D' - beta'(1-t) = t'(h/s), as beta' cancels
            qo = end_slope([x.real for x in U['u']], y, b, k, arb(0)); qi = end_slope([x.real for x in U['end']], y, b, k, a*a/(rp*rp+a*a))
            gam2 = abs(al)**2+b*p/16
            rec.append([complex(float(x.real), float(x.imag)) if isinstance(x, acb) else complex(float(x)) for x in (t, qq, qo, qi, be, z, a, d, p, y*C, y*bep, al*al/gam2, b*p/16/gam2, abs(al)/gam2.sqrt())])
    t, qq, qo, qi, be, z, a, d, p, om, ybp, Z2s, Y2, Z = np.array(rec).T
    Y2, Z = Y2.real, Z.real; Y = np.sqrt(Y2); n = len(t); pe = (4*d**2*p if chart in 'ABCDEFGHIT' else p).real   # factor of the end slopes in b_X
    s = t*(2-t); h = 1-be*s; o0 = np.zeros_like(t); D = T5.var(o0, 0)
    t1, t2, t3 = s/h, 2*(1-t)*s/h**3, -2*s**2/h**4+4*(1-t)**2*s/h**4+12*be*(1-t)**2*s**2/h**5
    inc = D*t1+D*D*(t2/2)+D*D*D*(t3/6); X = inc+t
    Q, W, Qo, Qi = T5.var(qq, 1), T5.var(om, 2), T5.var(qo, 3), T5.var(qi, 4)
    lam = 1/(2*(Qo+Qi)); s_ = X*(2-X); h_ = 1-s_*be; S = s_*(1/p); G = S/(h_*h_); mu = z/2-lam*Qo; c = 1-(s_*(a*d))*(lam*Qo); w_ = W+inc*ybp
    dens = (((c*c/S)*Z2s-(mu*mu)*(16*Y2))*(1+G*w_*w_)/Q-(lam*lam*Q)*(16*Y2))*.5
    null = (2/S-2*Q*(1-X)/(h_*S))*Z2s
    fact = np.array([math.prod(math.factorial(k_) for k_ in m) for m in IDX], float)
    def third(P):
        out = np.zeros((3, NV, NV, n), complex)
        for i in range(3):
            for j in range(NV):
                for k_ in range(NV):
                    m = [0]*NV; m[i] += 1; m[j] += 1; m[k_] += 1; out[i, j, k_] = P.c[POS[tuple(m)]]*fact[POS[tuple(m)]]
        return out
    RE = np.array([(1-Z**2)*(1-z.real), (1-Z**2)*z.real]); one, nul = np.ones(n), np.zeros(n)
    rays = [np.array(v_, complex) for v_ in ([one, nul, nul, nul, nul], [nul, one, nul, nul, nul], [nul, nul, one, nul, nul],
            [nul, RE[0], nul, one, nul], [nul, RE[1], nul, nul, one], [nul, nul, nul, one, nul], [nul, nul, nul, nul, one])]
    gen = np.random.default_rng(rng.randrange(2**32))
    def rand():
        w = 10.**gen.uniform(-3, 0, (NV, n))*np.exp(2j*np.pi*gen.random((NV, n))); w[1] += RE[0]*w[3]+RE[1]*w[4]; return w
    def parts(x):
        se = abs(x[3])+abs(x[4]); ax = abs(x[0])+abs(x[1])+abs(x[2])+se; kx = abs(x[1]-RE[0]*x[3]-RE[1]*x[4])+abs(x[2])
        return ax, ax-(1-pe)*se, kx, Z*abs(x[0])+kx+Z*Y*se
    third_ = [third(dens), third(dens-null)]; best = [0, 0]; pb = pa = 0; tries = [(x, t_) for x in rays for t_ in rays]+[(rand(), rand()) for _ in range(60)]+[(rand(), t_) for t_ in rays for _ in range(4)]+[(x, rand()) for x in rays for _ in range(4)]
    for x, tt in tries:
        ax, bx, kx, lx = parts(x); at, bt, kt, lt = parts(tt); right = K1*lx*at+K2*Y2*kt*ax
        pb = max(pb, (Z*bx/lx).max()); pa = max(pa, (Z*Y*ax/lx).max())
        for m in (0, 1):
            left = np.sqrt((abs(np.einsum('ijkn,jn,kn->in', third_[m], x, tt))**2).sum(0)); best[m] = max(best[m], (left/right).max())
    ok = max(best) <= 1 and pb <= cb and pa <= 2.1
    print(f'chart {chart}: {n} points on the contours, {len(tries)} pairs of increments at each')
    print(f'  two variations, left/right: {best[0]:.3f}, with the null Lagrangian subtracted {best[1]:.3f} (constants {K1:g}, {K2:g})')
    print(f'  Z b_X / l_X: {pb:.3f} (text {cb});  Z Y a_X / l_X: {pa:.3f} (text 2.1)')
    print('PASS' if ok else 'FAIL'); sys.exit(not ok)
