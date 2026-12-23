#!/usr/bin/env python3
"""Sample the partial derivatives behind the second-variation estimates and compare with the tables in the text.

The manuscript bounds every partial derivative, up to order three in (D, q, q_o, q_i), of the eight coefficient functions
B_0, R_0, R_1, B_1, B_0^*, J_s, J_r, L_1 by a table (one table per group of charts, certified in the archive by borders.py,
which works with majorants).  Here the derivatives themselves are computed, by truncated Taylor arithmetic written for this
purpose, at random points of the trial fields on the straight strip |Im zeta| <= .077, and the largest modulus found is
compared with the table.  This is a sampling test: it can expose a table entry that is too small, it proves nothing.

Usage: derivative_tables.py ROOT CHART [seed] [spins] [points per spin]       exit 1 if a table entry is exceeded
"""
import sys, os, itertools, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quadform import *
from specs import SPEC, panel_y

TABLES = {  # rows of the tables, orders 0..3 (or 0..2)
 '3': dict(B0=(1.5, 5.5, 37, 360), R0=(6.1, 23, 182, 2260), R1=(8, 87, 845, 11400), B1=(4.8, 12, 81, 930), B0s=(5.4, 14, 93, 1025), Js=(20, 90, 565), Jr=(39, 158, 970), L1=(5.5, 14, 86)),
 '4': dict(B0=(2, 9, 72, 880), R0=(9, 48, 550, 9200), R1=(9, 127, 1670, 30400), B1=(6, 20, 177, 2530), B0s=(7, 23, 198, 2770), Js=(21, 91, 571), Jr=(40, 162, 988), L1=(5, 12, 71)),
 '5': dict(B0=(3, 14, 135, 1960), R0=(11, 80, 1170, 24400), R1=(10, 189, 3110, 70800), B1=(7, 28, 311, 5460), B0s=(8, 32, 350, 5990), Js=(21, 92, 577), Jr=(41, 167, 1018), L1=(5, 12, 71)),
 '10': dict(B0=(4, 21, 221, 3530), R0=(12, 103, 1700, 40210), R1=(11, 229, 4220, 107820), B1=(8, 35, 442, 8655), B0s=(10, 43, 513, 9725), Js=(23, 99, 620), Jr=(50, 202, 1235), L1=(5, 12, 71)),
 '14': dict(B0=(4, 8, 27, 172), R0=(8, 17, 177, 2201), R1=(11, 42, 399, 5190), B1=(9, 15, 126, 1485), B0s=(9, 16, 134, 1540), Js=(23, 102, 638), Jr=(53, 216, 1317), L1=(5, 12, 71))}
for c in ('6', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'T'): TABLES[c] = TABLES['3']

IDX = [m for m in itertools.product(range(4), repeat=4) if sum(m) <= 3]; POS = {m: i for i, m in enumerate(IDX)}
PAIRS = [(POS[a], POS[b], POS[tuple(x+y for x, y in zip(a, b))]) for a in IDX for b in IDX if sum(a)+sum(b) <= 3]
FACT = np.array([math.prod(math.factorial(k) for k in m) for m in IDX], float)

class T3:
    """Taylor polynomial of degree three in four variables, vectorised over sample points"""
    __array_ufunc__ = None                                           # let numpy arrays defer to the operators below
    def __init__(s, c): s.c = c
    @staticmethod
    def const(v): c = np.zeros((len(IDX), len(v)), complex); c[0] = v; return T3(c)
    @staticmethod
    def var(v, i): x = T3.const(v); x.c[POS[tuple(int(j == i) for j in range(4))]] = 1; return x
    def lift(s, o): return o if isinstance(o, T3) else T3.const(np.broadcast_to(np.asarray(o, complex), s.c.shape[1:]).copy())
    def __add__(s, o): return T3(s.c+s.lift(o).c)
    __radd__ = __add__
    def __neg__(s): return T3(-s.c)
    def __sub__(s, o): return T3(s.c-s.lift(o).c)
    def __rsub__(s, o): return T3(s.lift(o).c-s.c)
    def __mul__(s, o):
        o = s.lift(o); r = np.zeros_like(s.c)
        for i, j, k in PAIRS: r[k] += s.c[i]*o.c[j]
        return T3(r)
    __rmul__ = __mul__
    def inv(s):
        w = s*(1/s.c[0]); w.c[0] = 0                                 # s = s0 (1+w), 1/s = (1-w+w^2-w^3)/s0
        return (1-w+w*w-w*w*w)*(1/s.c[0])
    def __truediv__(s, o): return s*o.inv() if isinstance(o, T3) else s*(1/np.asarray(o))
    def __rtruediv__(s, o): return s.lift(o)*s.inv()

if __name__ == '__main__':
    root, chart = sys.argv[1:3]; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    nspin = int(sys.argv[4]) if len(sys.argv) > 4 else 2; npt = int(sys.argv[5]) if len(sys.argv) > 5 else 100
    ctx.prec = 512; T = open_chart(root, chart); ctx.prec = int(1.3*T.m)+400
    rng = random.Random(f'tables-{seed}-{chart}'); npan = len(T.deg); rec = []
    for _ in range(nspin):
        spin = Fr(rng.choice([-1024, 1024, rng.randrange(-1024, 1025)]), 1024) if chart != 'T' else Fr(0)
        f = field_at(T, chart, spin); b = f.b; d = b.sqrt(); e = (1-b)/(1+b); a = 2*d/(1+b); rp = 1+e; k = b if not f.physical else arb(1)
        for _ in range(npt):
            i = rng.choice(list(range(npan))+[npan-1]*4+[npan-2]*2); lo, hi = T.edges[i], T.edges[i+1]
            y = q(lo+(hi-lo)*Fr(rng.randrange(1, 1025), 1024)); p = y*y
            zeta = acb(q(Fr(rng.randrange(0, 6000), 1000))*(1 if rng.random() < .8 else arb('.05')), q(Fr(rng.randrange(-77, 78), 1000)))
            r = 1+e*zeta.cosh(); RR = r*r+a*a; be = a*a/RR; z = 2*rp/RR; v = (rp/r).root(8)
            U = f.jets(v, acb(y)); X2 = v**(2*f.t.s); V = U['V']; F = 1+k*(U['u'][0]+X2*V[0, 0]); Fy = k*(U['u'][1]+X2*V[0, 1])
            t = p*F; tp = F+y*Fy/2; s = t*(2-t); qq = (1-be*s)*tp/(s/p)
            qo = end_slope([x.real for x in U['u']], y, b, k, arb(0)); qi = end_slope([x.real for x in U['end']], y, b, k, a*a/(rp*rp+a*a))
            rec.append([complex(float(x.real), float(x.imag)) if isinstance(x, acb) else complex(float(x)) for x in (t, qq, qo, qi, be, z, a, d, p)])
    t, qq, qo, qi, be, z, a, d, p = np.array(rec).T
    s = t*(2-t); h = 1-be*s
    D = T3.var(np.zeros_like(t), 0)
    t1, t2, t3 = s/h, 2*(1-t)*s/h**3, -2*s**2/h**4+4*(1-t)**2*s/h**4+12*be*(1-t)**2*s**2/h**5
    X = D*(t1+0*t)+D*D*(t2/2)+D*D*D*(t3/6)+t
    Q, Qo, Qi = T3.var(qq, 1), T3.var(qo, 2), T3.var(qi, 3)
    lam = 1/(2*(Qo+Qi)); Om = d*(lam*Qo); s_ = X*(2-X); h_ = 1-be*s_; S = s_/p; G = S/(h_*h_); mu = z/2-lam*Qo; c = 1-(a*s_)*Om
    fun = dict(B0=c*c/(2*Q*S), R0=c*c/(h_*h_*Q), R1=-16*(mu*mu)*G/Q, B1=Q*(2*be-2/(2-X))/h_-(a*Om)/Q+(p*S)*(a*a)*(Om*Om)/(2*Q))
    fun['B0s'] = (2*Q-1)*(2*Q-1)/(2*Q*S)+p*fun['B1']
    fun['Js'] = -8*(lam*lam)*(Q+(1-z)*Qo+z*Qi)/(Q*Q); fun['Jr'] = -32*(lam*lam)*Qo*Qi/(Q*Q); fun['L1'] = 8*(mu*mu/(Q*Q)-lam*lam)
    # the load identity used at the two ends: L_1 = J_s (q - r_z.q) + J_r z(1-z)
    ident = fun['L1']-(fun['Js']*(Q-(1-z)*Qo-z*Qi)+fun['Jr']*z*(1-z)); bad = float(np.max(np.abs(ident.c))) > 1e-8
    print(f'chart {chart}: {len(t)} points; identity for L_1 {"FAILS" if bad else "holds"} (largest coefficient of the difference {np.max(np.abs(ident.c)):.1e})')
    order = np.array([sum(m) for m in IDX])
    for nm, row in TABLES[chart].items():
        val = np.abs(fun[nm].c)*FACT[:, None]; out = []
        for n, bound in enumerate(row):
            top = val[order == n].max(); out.append(f'{top:9.4g}/{bound:<7g}'); bad |= top > bound
        print(f'  {nm:<4}', ' '.join(out))
    print('PASS' if not bad else 'FAIL'); sys.exit(bool(bad))
