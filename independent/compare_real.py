"""Second derivation of the inequality used to compare two real solutions (section "Comparison without analytic continuation").

P_R is evaluated straight from its definition: the density T of section "Boundary problem" plus the pure load term, its
second-order remainder at the base field, and one derivative along the vector field of the multiplier, taken as a
central difference in 160-digit arithmetic.  The completed squares and averaged rows of the original program are not used.

At random points of one chart this script
  1. computes the 5x5 matrix of P_R for infinitesimal differences, and checks that it lies in the enclosure of the original program;
  2. draws finite differences (u,v,E_o,E_i) in the allowed cube, minimizes over the unbounded variable w exactly,
     and checks  P_R > 2^-13 |(u,V,W_u,e_o,e_i)|^2;
  3. checks that these values lie in the enclosure that the original program returns for the whole cube.
Usage: compare_real.py PROOF CHART SEED NSPIN NPT [PROGRAM TABLES]     (without PROGRAM only step 2 and the pivots)
"""
import sys, os, subprocess, random, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trial import *
from maxwell import open_chart, field_at
from quadform import end_slope
from specs import SPEC, panel_y
from mpmath import mp, mpf, log, sqrt, cosh, sinh, exp, matrix
mp.dps = 160
FLOOR = mpf(2)**-13
two = lambda *a: (a[:2], (), a[2:], ())
six = lambda *a: tuple(tuple(x.split()) for x in a)
low = {Fr(3, 2): two('4', '0', '4', '1.2')}
# multiplier parameter j -> (P_o0, P_o1, P_i0, P_i1); distance.  Typed from the manuscript.
REAL = {
 '3': ({Fr(3, 2): two('4', '0', '4', '1.2'), Fr(5, 4): two('2.3', '1.45', '2.5', '1.05')}, '.025'),
 '4': ({Fr(5, 4): two('1.75', '2.48', '2.65', '.26')}, '.025'),
 '5': ({Fr(31, 32): six('2.472 4.763 4.872', '-4.245 -12 -12', '4.036 5.771 -1.639', '-12 -12 -12')}, '.015'),
 '6': (low, '.025'), 'A': (low, '.025'),
 '10': ({Fr(7, 8): six('6.312 5.018 8.441', '-16 -16 -16', '1.903 3.792 -10.692', '-3.924 12.405 16')}, '.004'),
 '14': ({Fr(7, 8): six('8.475 2.544 18.582 -24 24 24 -20.497 -3.557 24', '-24 -13.108 -11.059 -24 3.61 -24 -24 -24 -9.177',
                       '1.351 4.687 -17.56 24 -24 -24 8.591 24 -17.985', '-.584 3.916 24 24 -.136 24 24 24 24')}, '.004'),
 **{c: (low, '.025') for c in 'BCDEFGHIT'}}
def mpq(x): x = Fr(x); return mpf(x.numerator)/x.denominator
def num(x): return mpf(x.real.mid().str(170, radius=False) if isinstance(x, acb) else x.mid().str(170, radius=False))
class Point:
    """radial functions and base state at one real radius xi and label p=y^2"""
    def __init__(s, fld, xi, y):
        b = fld.b; s.b = num(b); s.y = mpq(y); s.d = sqrt(s.b); s.e = (1-s.b)/(1+s.b); s.a = 2*s.d/(1+s.b); s.rp = 1+s.e; s.h0 = (1+s.b)/2
        s.r = 1+s.e*cosh(xi); R = s.r**2+s.a**2; s.A = s.e*sinh(xi)/R; s.be = s.a**2/R; s.z = 2*s.rp/R; s.bep = -s.be*2*s.r*s.e*sinh(xi)/R
        s.W = cosh(xi)/sinh(xi); s.thA = 1-2*s.r*s.A/s.W
        s8 = fld.t.s; v = arb(mp.nstr((s.rp/s.r)**(mpf(1)/s8), 165)); U = fld.jets(v, q(y)); k = arb(1) if fld.physical else b
        w1 = 1+3*v
        if fld.moebius: U = fld.jets(4*v/w1, q(y))
        V, V1 = U['V'], U['V'][1, 0]*(4/w1**2 if fld.moebius else 1); X2 = v**(2*s8)
        F = num(1+k*(U['u'][0]+X2*V[0, 0])); Fy = num(k*(U['u'][1]+X2*V[0, 1])); Fv = num(k*(2*s8*v**(2*s8-1)*V[0, 0]+X2*V1)); v = num(v)
        p = s.y**2; s.t = p*F; S = F*(2-s.t); s.h = 1-s.be*p*S; s.q = s.h*(F+s.y*Fy/2)/S
        s.D = log(s.t/(2-s.t))/2+s.be*(1-s.t); tz = p*Fv*(-v/s8*s.e*sinh(xi)/s.r)
        s.w = s.y*(tz*s.h/(p*S)+s.bep*(1-s.t))                                    # y D' at fixed label
        qo = end_slope([x.real if isinstance(x, acb) else x for x in U['u']], q(y), b, k, arb(0))
        qi = end_slope([x.real if isinstance(x, acb) else x for x in U['end']], q(y), b, k, b/(1+b))      # beta_+ = b/(1+b)
        s.state = (s.D, s.q, s.w, num(qo), num(qi))
    def angle(s, D):
        t = s.t
        for _ in range(60):
            st = t*(2-t); step = (log(t/(2-t))/2+s.be*(1-t)-D)*st/(1-s.be*st); t -= step
            if abs(step) < mpf(10)**-150*t: break
        return t
    def density(s, D, q_, w, qo, qi):
        """(T + k^2 lambda^2 r_z.q)/A^2 with T=(K R/q - p L^2 q)/2, everything from the definitions"""
        p = s.y**2; t = s.angle(D); st = t*(2-t); S = st/p; h = 1-s.be*st; G = S/h**2; lam = 1/(2*(qo+qi)); O = lam*qo; L = s.d*lam
        c = 1-s.a*st*s.d*O; mu = s.z/2-O; K = s.A**2*c*c/S-s.b*p*mu*mu; C = w/s.y-s.bep*(1-t); RR = 1+p*G*C*C
        return ((K*RR/q_-p*L*L*q_)/2+p*L*L*((1-s.z)*qo+s.z*qi))/s.A**2
    def remainder(s, dl):
        """second-order Taylor remainder of the density at the base state"""
        eta = mpf(10)**-35; f = lambda x: s.density(*[a+x*b for a, b in zip(s.state, dl)])
        return f(1)-f(0)-(f(eta)-f(-eta))/(2*eta)
def PR(fld, xi, y, j, rows):
    """returns the function (u,v,w,E_o,E_i) -> P_R at this radius and label, and the point"""
    j = mpq(j); e = None; P0 = Point(fld, xi, y); e = P0.e
    rho2 = (e*sinh(xi))**2; H = (rho2-j*j)/(rho2+j*j); Hr = 1-H*H; g = 5*Hr/4; gr = -5*H*Hr/2; W = P0.W; g0 = g/W; eps = mpf(10)**-25
    Pp, Pm = Point(fld, xi-eps*H/W, y), Point(fld, xi+eps*H/W, y)                 # -H d/drho,  d/drho = W^-1 d/dxi
    zr = P0.z; p = P0.y**2; zrho = -zr*2*P0.r*e*sinh(xi)/(P0.r**2+P0.a**2)/W
    def null(c0, c1, B, sign):
        den = 1+B*p; val = der = mpf(0)
        for n in range(max(len(c0), len(c1))):
            w = (mpf(c0[n]) if n < len(c0) else 0)+p/den*(mpf(c1[n]) if n < len(c1) else 0); val += w*zr**n; der += n*w*zr**(n-1) if n else 0
        return sign*(P0.thA*val+der*zrho)/den
    No, Ni = null(rows[0], rows[1], mpf('2.3'), 1), null(rows[2], rows[3], mpf(4), -1)
    def f(u, v, w, Eo, Ei):
        move = lambda s: (u*(1+s*g0), v*(1+s*g0), w*(1+s*(g0+Hr))+s*P0.y*gr*u, Eo, Ei)
        der = (Pp.remainder(move(eps))-Pm.remainder(move(-eps)))/(2*eps)
        return der-(Hr+H*P0.thA)*P0.remainder((u, v, w, Eo, Ei))+P0.b*p*(No*Eo**2+Ni*Ei**2)
    return f, P0
def scaled(P0, n):
    """(u,V,W_u,e_o,e_i) -> (u,v,w,E_o,E_i);  the end n carries the factor gamma"""
    p = P0.y**2; k = P0.d*P0.y; ga = sqrt(P0.A**2+P0.b*p/16); Z = P0.A/ga; Y2 = k*k/ga**2/16; sc = [ga/k if i == n else 1/k for i in (0, 1)]
    def to(x):
        Eo, Ei = x[3]*sc[0], x[4]*sc[1]; return x[0], Z*x[1]+Y2*((1-P0.z)*Eo+P0.z*Ei), Z*x[2], Eo, Ei
    def back(s):
        u, v, w, Eo, Ei = s; return [u, (v-Y2*((1-P0.z)*Eo+P0.z*Ei))/Z, w/Z, Eo/sc[0], Ei/sc[1]]
    return to, back
def block(line):
    """[i][k] -> (value, radius) for the first five variables; the program for chart A prints two more, for errors of the base field"""
    w = list(map(float, line.split())); n = round((len(w)/2)**.5); assert 2*n*n == len(w) and n in (5, 7)
    return [[(w[2*(n*i+k)], w[2*(n*i+k)+1]) for k in range(5)] for i in range(5)]
def pivots(M):
    M = [[M[i][k] for k in range(5)] for i in range(5)]; out = []
    for i in range(5):
        out.append(M[i][i])
        for k in range(i+1, 5):
            for l in range(k, 5): M[k][l] -= M[i][k]*M[i][l]/M[i][i]
    return out
if __name__ == '__main__':
    root, chart, seed, nspin, npt = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); exe, tab = (sys.argv[6:8]+[None, None])[:2]
    table, dist = REAL[chart]; ctx.prec = 640; T = open_chart(root, chart); ctx.prec = int(1.3*T.m)+640; rng = random.Random(f'{seed}-{chart}')
    N = SPEC.get(chart, dict(pan=None))['pan']; worst = 0; lowpiv = 9; ratio = 9; cnt = finite = outside = failed = 0; at = None; dm = mpf(dist)
    expo = int(open(f'{tab}/G0.tbl').read(64).split()[2]) if tab else 8
    for _ in range(nspin):
        z = Fr(rng.randrange(1, 1025), 1024) if chart == 'T' else Fr(rng.randrange(-1024, 1025), 1024); fld = field_at(T, chart, z)
        jj = (Fr(3, 2) if z <= Fr(1, 2) else Fr(5, 4)) if chart == '3' else list(table)[0]; pts = []
        for _ in range(npt):
            if N: panel = rng.choice([0, 1, 5, 10, N-4, N-3, N-2, N-1, N-1]); y = panel_y(chart, panel, Fr(rng.randrange(-1023, 1024), 1024))
            else: y = Fr(rng.randrange(1, 1024), 1024)*Fr(1, 2**rng.choice([0, 0, 0, 1, 2, 5, 9]))
            pts.append((Fr(rng.randrange(80, 1023), 1024), y))
        code = {}
        if exe:
            for name, delta in (('small', '1e-13'), ('full', dist)):
                r = subprocess.run([exe, str(int(z*1024)), str(int(z*1024)), 'point'], input='\n'.join(f'{float(a)!r} {float(y)!r}' for a, y in pts)+'\n', capture_output=True, text=True,
                                   env=dict(os.environ, OUTPUT=tab, DELT=delta, DELD='-1', DELE='-1', LOSS='1', MULT=str(float(jj)), OMP_NUM_THREADS='1'))
                L = r.stdout.splitlines(); assert len(L) == npt, (chart, float(z), name, len(L), r.stderr[-300:]); code[name] = [block(l) for l in L]
        for i_, (a8, y) in enumerate(pts):
            xi = -expo*log(mpq(a8)); f, P0 = PR(fld, xi, y, jj, table[jj]); x = exp(-xi)
            n = 1 if x > (mpf('.8')*P0.e if chart == '14' else mpf('.26')) else 0; to, back = scaled(P0, n); h = mpf(10)**-20
            unit = lambda *I: [h if k in I else mpf(0) for k in range(5)]
            Q = [f(*to(unit(i)))/h**2 for i in range(5)]
            M = [[Q[i] if i == k else None for k in range(5)] for i in range(5)]
            for i in range(5):
                for k in range(i+1, 5): M[i][k] = M[k][i] = (f(*to(unit(i, k)))/h**2-Q[i]-Q[k])/2
            piv = min(pivots([[M[i][k]-(FLOOR if i == k else 0) for k in range(5)] for i in range(5)])); cnt += 1
            if piv < lowpiv: lowpiv = piv; at = [float(z), float(a8), float(y)]
            if exe:
                for i, k in itertools.product(range(5), repeat=2):
                    m = float(M[i][k]); c, rad = code['small'][i_][i][k]; size = max(1e-3, abs(m)); dev = abs(m-c); worst = max(worst, dev/size)
                    outside += dev > rad+1e-12*size
            for trial_ in range(6):
                s = [dm*(rng.choice((-1, 1)) if trial_ < 4 else mpq(Fr(rng.randrange(-1000, 1001), 1000))) for _ in range(4)]
                val = lambda w: f(s[0], s[1], w, s[2], s[3])-FLOOR*sum(c*c for c in back((s[0], s[1], w, s[2], s[3])))
                Zs = to([0, 0, 1, 0, 0])[2]; v0, v1, v2 = val(mpf(0)), val(Zs), val(-Zs); qa, qb = (v1+v2)/2-v0, (v1-v2)/2      # exact quadratic in w/Z
                finite += 1; mn = v0-qb*qb/(4*qa) if qa > 0 else mpf(-1); wm = -qb/(2*qa)*Zs if qa > 0 else 0
                X = back((s[0], s[1], wm, s[2], s[3])); rel = mn/sum(c*c for c in X); ratio = min(ratio, rel); failed += not mn > 0
                if exe:
                    for w in (wm, Zs*mpq(Fr(rng.randrange(-3000, 3001), 100))):
                        X = [float(c) for c in back((s[0], s[1], w, s[2], s[3]))]; C = code['full'][i_]; true = float(f(s[0], s[1], w, s[2], s[3]))
                        mid = sum(X[i]*X[k]*C[i][k][0] for i in range(5) for k in range(5)); rad = sum(abs(X[i]*X[k])*C[i][k][1] for i in range(5) for k in range(5))
                        outside += not abs(true-mid) <= rad*(1+1e-9)+1e-13*sum(c*c for c in X)
    out = dict(chart=chart, seed=seed, points=cnt, smallest_pivot=float(lowpiv), at=at, finite_differences=finite, violations=failed, smallest_finite_margin=float(ratio))
    if exe: out.update(worst_relative_entry_difference=worst, outside_enclosure=outside)
    print(json.dumps(out)); sys.exit(1 if failed or outside or worst > 1e-3 or not lowpiv > 0 else 0)
