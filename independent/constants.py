#!/usr/bin/env python3
"""Re-derive the hand-computed constants of the existence proof.

The written proof turns box-checked inequalities on the trial fields into a chain of explicit
constants (contour gain, traces, kernels, products, second variations, pointwise estimate,
exterior estimate, Newton iteration).  The archive checks the partial-derivative tables
(borders.py) and a few integrals, but the chain itself is arithmetic done in the text, seven
times over, once per group of spin charts.  This script repeats that arithmetic in ball
arithmetic (python-flint, 128 bits), from the formulas in the text.

What it does NOT do: it does not prove the inequalities that enter as inputs (those are the
interval-box checks and the residual norms), and it does not check the functional-analytic
steps that say which formula is to be evaluated.

Bands:  3, 6, 4, 5, 10, 14 (chart numbers) and S (all slow-rotation charts A-I and T).

Usage:  constants.py [-v]          exit status 1 if any inequality is not certified.
"""
import sys
from fractions import Fraction
from flint import arb, acb, ctx, fmpq

ctx.prec = 128
BANDS = ("3", "6", "4", "5", "10", "14", "S")
verbose = "-v" in sys.argv[1:]
rows, failed = [], []


def q(x):
    """Exact decimal string or number -> ball."""
    if isinstance(x, (arb, fmpq)):
        return arb(x)
    f = Fraction(str(x))
    return arb(fmpq(f.numerator, f.denominator))


def check(kind, band, where, what, a, b):
    if not (isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction))):      # rationals are compared exactly
        a, b = q(a), q(b)
    ok = bool(a <= b) if kind == "<=" else bool(a < b) if kind == "<" else bool(a > b) if kind == ">" else bool(a >= b)
    rows.append((band, where, what, ok))
    a, b = q(a), q(b)
    if not ok:
        failed.append((band, where, what, a.str(8), kind, b.str(8)))
    if verbose or not ok:
        print(f"{'ok  ' if ok else 'FAIL'} [{band:>2}] {where:<11} {what:<58} {a.str(7, radius=False):>14} {kind} {b.str(7, radius=False)}")


def le(*a): check("<=", *a)
def lt(*a): check("<", *a)
def gt(*a): check(">", *a)
def ge(*a): check(">=", *a)


pi = arb.pi()
sqrt = lambda x: q(x).sqrt()
atan = lambda x: q(x).atan()
log = lambda x: q(x).log()
amax = lambda *v: __import__("functools").reduce(lambda x, y: x.max(y), [q(t) for t in v])
amin = lambda *v: __import__("functools").reduce(lambda x, y: x.min(y), [q(t) for t in v])
fact = (1, 1, 2, 6)


def quad(f, a, b):
    """Rigorous integral of a real analytic f over [a,b]."""
    r = acb.integral(lambda z, _: f(z), acb(q(a)), acb(q(b)), rel_tol=arb(2) ** -60, abs_tol=arb(2) ** -60)
    return r.real


def per(**kw):
    return kw


# -------------------------------------------------------------------------------------------------
# Inputs: ranges of the charts and constants assumed from the box checks, one column per band.
# -------------------------------------------------------------------------------------------------
def col(values):
    if len(values) != len(BANDS):
        raise ValueError(values)
    return dict(zip(BANDS, values))


F = Fraction
R = lambda x: x if isinstance(x, Fraction) else Fraction(str(x))      # exact rational
bmin = col([F(923, 6323), F(3, 73), F(3, 8), F(89, 143), F(273, 349), F(22, 25), None])
bmax = col([F(1917, 4517), F(7, 37), F(5, 8), F(89, 113), F(399, 451), F(33, 35), F(33, 160) ** 2])
emin = {k: None if v is None else F(1 - v, 1 + v) for k, v in bmax.items()}
kcoef = col([".08", ".08", ".048", ".036", ".028", ".028", ".08"])           # coefficient of |P|^2 in the energy
dist = col([".28", ".28", ".218", ".166", ".14", ".14", ".28"])             # contour distance / height loss
etamax = col([".025", ".025", ".025", ".025", ".015", ".015", ".015"])
Dw = col([".183", ".101", ".306", ".394", ".442", ".469", ".5"])            # weight at small xi
nrm = col(["3.67", "3.67", "4.74", "5.47", "6.2", "6.2", "3.67"])
tM, tm = q(F(5, 64)), q(F(3, 64))
Ggain = col([10, 10, 12, 14, "14.2", "14.2", 10])
Eo = col([14, 14, 11, 10, 14, None, 6])
Etot = col([70, 90, 60, 60, 66, 29, 19])
ZUE = col([445, 325, 312, 345, 350, 154, 104])
c0 = col([130, 160, 130, 140, 165, 86, 40])
c1 = col([100, 130, 125, 175, 235, 164, 42])
c2 = col([600, 770, 960, 1810, 2890, 2115, 260])
lX = col([165, 125, 125, 135, 135, 66, 44])

# -------------------------------------------------------------------------------------------------
# 0. Charts: the constants above are uniform on the b-intervals, which cover (0, 33/35].
# -------------------------------------------------------------------------------------------------
ge("6", "charts", "sqrt(b_min)/2 >= .101", sqrt(bmin["6"]) / 2, ".101")
for k in ("3", "4", "5", "10", "14"):
    ge(k, "charts", "sqrt(b_min)/2 >= weight constant", sqrt(bmin[k]) / 2, Dw[k])
order = ["6", "3", "4", "5", "10", "14"]
for lo, hi in zip(order, order[1:]):
    gt(hi, "charts", f"chart {hi} starts before chart {lo} ends", bmax[lo], bmin[hi])
ge("3", "charts", "b >= .135 on chart 3", bmin["3"], F(135, 1000))
ge("6", "charts", "slow range d=33/160 reaches chart 6", F(33, 160) ** 2, bmin["6"])
slow = {"A": (F(9, 160), F(4, 7)), "B": (F(5, 1088), F(6, 11)), "C": (F(37, 100000), F(29, 50)), "D": (F(29, 10 ** 6), F(14, 25)),
        "E": (F(27, 10 ** 7), F(27, 50)), "F": (F(27, 10 ** 8), F(27, 50)), "G": (F(27, 10 ** 9), F(27, 50)),
        "H": (F(27, 10 ** 10), F(27, 50)), "I": (F(43, 10 ** 11), F(1, 2))}
dlo = {c: v * (1 - s) / (1 + s) for c, (v, s) in slow.items()}
dhi = {c: v * (1 + s) / (1 - s) for c, (v, s) in slow.items()}
le("S", "charts", "chart A ends at 33/160", dhi["A"], F(33, 160))
ge("S", "charts", "chart A ends at 33/160 (other side)", dhi["A"], F(33, 160))
for a, b in zip("ABCDEFGH", "BCDEFGHI"):
    gt("S", "charts", f"slow chart {b} overlaps {a}", dhi[b], dlo[a])
gt("S", "charts", "tail family d<=1.5e-10 overlaps I", F(15, 10 ** 11), dlo["I"])
b = F(33, 35)
le("14", "charts", "e(33/35) = 1/34", abs((1 - b) / (1 + b) - F(1, 34)), 0)
gt("14", "charts", "a(33/35) = sqrt(1155)/34 > .99956738", 2 * sqrt(b) / (1 + q(b)), "0.99956738")
le("14", "charts", "  equals sqrt(1155)/34 (squares)", abs(4 * b / (1 + b) ** 2 - F(1155, 34 ** 2)), 0)

# -------------------------------------------------------------------------------------------------
# 1. Contour gain
# -------------------------------------------------------------------------------------------------
gU = col(["3.5", "3.5", "4.3", "5.1", 8, 8, "3.5"])
gp = col(["3.65", "3.65", "4.1", "5.1", "5.6", "5.6", "3.65"])
p1 = col(["7.6", "7.6", "9.51", 11, None, None, "7.6"])
p2 = col(["7.8", "7.8", 10, "11.8", None, None, "7.8"])
le("*", "contours", "|J| <= 1.009 from |H'|<=1.5", sqrt(1 + (q("1.5") * tM) ** 2), "1.009")
le("3", "contours", "|J| <= 1.009 up to height 11/128", sqrt(1 + (q("1.5") * q(F(11, 128))) ** 2), "1.009")
# H' = 4 sqrt(v(v+e^2/j^2))/(1+v)^2 with e<=1, j>=27/32 (squared, maximum over v by a fine rigorous cover)
for k, j in (("3", F(15, 16)), ("6", F(5, 4)), ("4", F(7, 8)), ("5", F(27, 32)), ("10", F(27, 32)), ("14", F(27, 32)), ("S", F(5, 4))):
    ek = F(1) if k == "S" else (1 - bmin[k]) / (1 + bmin[k])
    r = q(ek * ek / (j * j))
    best = arb(0)
    n = 400
    for i in range(n):                                  # v = s/(1-s), s in [i/n,(i+1)/n]: H'^2 = 16 s(1-s)^2 (s + r(1-s))
        s = (q(F(i, n))).union(q(F(i + 1, n)))
        best = best.max(16 * s * (1 - s) ** 2 * (s + r * (1 - s)))
    le(k, "contours", "|H_j'|^2 <= 1.5^2 (inner contour)", best.upper(), "2.25")
ge("*", "contours", "  distance .28 <= (2/7)/sqrt(1+(1.5*5/64)^2)", q(F(2, 7)) / sqrt(1 + (q("1.5") * tM) ** 2), ".28")
ge("4", "contours", "  distance .218 (min h_b = 2/9)", q(F(2, 9)) / sqrt(1 + (q("1.5") * tM) ** 2), ".218")
ge("5", "contours", "  distance .166 (min h_b = 11/65)", q(F(11, 65)) / sqrt(1 + (q("1.5") * tM) ** 2), ".166")
ge("10", "contours", "  distance .14 (min h_b = 1/7)", q(F(1, 7)) / sqrt(1 + (q("1.5") * tM) ** 2), ".14")
for k in BANDS:
    K = q(kcoef[k])
    le(k, "contours", "1/sqrt(.93 k) <= norm constant", 1 / sqrt(q(".93") * K), nrm[k])
    A1 = sqrt((4 / K + (2 * tM * q(gU[k])) ** 2) / q(".93"))
    A2 = sqrt(4 * (1 + (q(gp[k]) * tM) ** 2) / (q(".93") * K))
    if k in ("10", "14"):
        lt(k, "contours", "gain: (1.009/2) max(...) < 14.2", q("1.009") / 2 * amax(sqrt(5) * A1, A2), Ggain[k])
    else:
        le(k, "contours", "test function, label derivative", A1, p1[k])
        le(k, "contours", "test function, radial derivative", A2, p2[k])
        le(k, "contours", "gain: (1.009/2) sqrt(5 p1^2+p2^2)", q("1.009") / 2 * sqrt(5 * q(p1[k]) ** 2 + q(p2[k]) ** 2), Ggain[k])

# -------------------------------------------------------------------------------------------------
# 2. Outer trace        t m .93 Al b0 int_0^{1/18} ds/(Ah^2 s^2 + b0/16) > eo
# -------------------------------------------------------------------------------------------------
def outer(t, m, Al, Ah, b0):
    t, m, Al, Ah, b0 = map(q, (t, m, Al, Ah, b0))
    return t * m * q(".93") * Al * b0 * 4 / (Ah * b0.sqrt()) * (4 * Ah / (18 * b0.sqrt())).atan()


for k, par, eo in (("3", (".005", ".84", "1.95", "5.1", ".135"), ".00275"), ("6", (".005", ".90", "1.55", "2.04", ".041"), ".00296"),
                   ("4", (".005", ".90", "1.55", "2.04", ".375"), ".00495"), ("5", (".005", ".90", "1.55", "2.04", ".622"), ".00523"),
                   ("10", (".0025", ".90", "1.55", "2.04", ".782"), ".00266")):
    gt(k, "traces", "outer trace coefficient", outer(*par), eo)
    le(k, "traces", "[E_o] constant from both contours", 1 / sqrt(2 * q(eo)), Eo[k])
w = sqrt(q("1.031") * q(".059"))
gt("14", "traces", "outer trace coefficient", q(".0025") * q(".996") * q(".91") * q(".88") / q("1.627") / w * (q(".25") * sqrt(q("1.031") / q(".059"))).atan(), ".004")
le("14", "traces", "[E_o] constant", 1 / sqrt(".008"), 12)
gt("S", "traces", "outer trace coefficient", q(".005") * q(".90") * q(".93") * q("1.55") / (q("2.04") / 4) * atan("2.04"), F(1, 72))
le("S", "traces", "[E_o]^2: 72/2 <= 6^2", F(72, 2), 36)

# -------------------------------------------------------------------------------------------------
# 3. Inner trace on labels above the cut-off; monotone factors evaluated at the unfavourable ends
# -------------------------------------------------------------------------------------------------
Ein = {}
for k, t, AW, z0, b0, Ac, s0, y0, ys, ei, E1 in (
        ("3", ".005", ".13", ".90", ".135", ".23", ".086", ".009", ".02", ".00021", 49),
        ("6", ".005", ".165", ".87", ".041", ".256", ".086", ".018", ".027", ".00013", 63),
        ("4", ".005", ".086", ".88", ".375", ".17", ".079", ".005", ".02", ".00043", 35),
        ("5", ".005", ".051", ".92", ".622", ".113", ".079", ".0025", ".02", ".000505", 32),
        ("10", ".0025", ".028", ".94", ".782", ".058", ".079", ".00125", ".02", ".000327", 40)):
    t, AW, z0, b0, Ac, s0 = map(q, (t, AW, z0, b0, Ac, s0))
    t0 = lambda y: (s0 ** 2 + b0 * q(y) ** 2 / (16 * Ac ** 2)).sqrt()
    for lo, hi in ((y0, ys), (ys, 1)):
        gt(k, "traces", f"inner trace coefficient on [{lo},{hi}]", t * AW * z0 * b0 / Ac ** 2 * q(lo) / t0(lo) * (q(".5") / t0(hi)).atan(), ei)
    le(k, "traces", "[E_i] constant above the cut-off", 1 / sqrt(2 * q(ei)), E1)
    Ein[k] = E1
r = sqrt("1.027")
W14 = lambda y: (q("1.027") * q(".00505") ** 2 + q(".627") * q(y) ** 2).sqrt()
for lo, hi in ((".00095", ".01"), (".01", 1)):
    gt("14", "traces", f"inner trace coefficient on [{lo},{hi}]", q(".0025") * q(".996") * 2 * q(".88") * q(lo) / (r * W14(lo)) * (q(".5") * r / W14(hi)).atan(), ".0012")
le("14", "traces", "both traces together", 1 / sqrt(".0024"), "20.5")
tS = lambda l: (q(".086") ** 2 + (q(l) / q("1.048")) ** 2).sqrt()
for lo, hi in ((".012", ".020"), (".020", ".207")):
    gt("S", "traces", f"inner trace coefficient on l in [{lo},{hi}]", q(".005") * q(".19") * q(".86") * q(lo) / (q(".262") ** 2 * tS(lo)) * (q(".5") / tS(hi)).atan(), F(1, 450))
le("S", "traces", "[E_i]^2: 450/2 <= 15^2", F(450, 2), 225)
Ein["S"] = 15

# -------------------------------------------------------------------------------------------------
# 4. Small labels: Cauchy kernel with Gaussian weight
# -------------------------------------------------------------------------------------------------
gtail = lambda c, x: (-q(c) * q(x) ** 2).exp()
near2 = quad(lambda z: (-20 * z * z).exp() / (z * z + acb(q(".045")) ** 2), 0, ".25")
far2 = 4 * quad(lambda z: (-20 * z * z).exp() / (z * z), ".25", 3) / 4 + gtail(20, 3)
lt("*", "traces", "int exp(-20 x^2)/|zeta|^2 < 39", near2 + far2, 39)
# weighted first-power integral: int_0^.25 exp(-10x^2)/sqrt(x^2+.045^2) + int_.25^inf exp(-10x^2)/x  (tail: <= exp(-.625)/1.25)
near1 = quad(lambda z: (-10 * z * z).exp() / (z * z + acb(q(".045")) ** 2).sqrt(), 0, ".25")
le("*", "traces", "tail int_{1/4}^inf exp(-10x^2)/x <= e^{-5/8}/1.25", quad(lambda z: (-10 * z * z).exp() / z, ".25", 3) + gtail(10, 3), gtail(10, ".25") / q("1.25"))
lt("*", "traces", "int exp(-10 x^2)/|zeta| < 2.86", near1 + gtail(10, ".25") / q("1.25"), "2.86")
near14 = quad(lambda z: (-20 * z * z).exp() / (z * z + acb(q(".045")) ** 2).sqrt(), 0, ".25")
far14 = quad(lambda z: (-20 * z * z).exp(), ".25", 3) + gtail(20, 3)
lt("14", "traces", "weighted integral for the improved bound < 3.2", q("1.04") * near14 + 16 * far14, "3.2")
Kc = q("4.4") / (2 * pi)
for k, s1, rE in (("3", 38, ".058"), ("6", 51, ".052"), ("4", 38, ".059"), ("5", 39, ".055"), ("10", 41, ".056")):
    le(k, "traces", "energy part of the small-label trace", Kc * sqrt(39 / (q(".93") * q(kcoef[k]) * q(Dw[k]))), s1)
    lt(k, "traces", "trace part of the small-label trace < .12", q("2.86") * Kc * q(rE), ".12")
    le(k, "traces", "[E]: combine by squares", sqrt(q(Eo[k]) ** 2 + q(Ein[k]) ** 2 + ((s1 + q(".12") * q(Eo[k])) / q(".88")) ** 2), Etot[k])
le("14", "traces", "energy part of the small-label trace", Kc * sqrt(q("3.2") / (q(".469") * q(".028"))), 11)
lt("14", "traces", "trace part of the small-label trace < .25", q("2.86") * Kc * q(".123"), ".25")
le("14", "traces", "[E]: combine by squares", sqrt(q("20.5") ** 2 + ((11 + 3) / q(".75")) ** 2), 29)
le("S", "traces", "small-label inner trace", (q("2.2") / pi * sqrt(39 * q(".012") / (q(".19") * q(".08")) + q(".05") / (q(".5") * q(".08") * q(".93"))) + q(".19") * 6) / q(".81"), "6.5")
le("S", "traces", "[E]: combine by squares", sqrt(36 + 225 + q("6.5") ** 2), 19)
le("S", "traces", "trace part of the small-label trace <= .19", q("2.86") * Kc * q(".091"), ".19")

# -------------------------------------------------------------------------------------------------
# 5. Sum over contours of int A U^2, and ||ZUE||
# -------------------------------------------------------------------------------------------------
AU = {"3": 40, "6": 13, "4": 27, "5": 33, "10": 28, "14": 28, "S": 29}
d = q(".652")
le("3", "traces", "sum int A U^2 <= 40 y", 2 * (4 * d + q("5.1") * 2 * pi * d / q("1.25")), 40)
for k, dd, e in (("6", ".435", F(15, 22)), ("4", ".791", F(3, 13)), ("5", ".888", F(12, 101))):
    lt(k, "traces", f"sum int A U^2 < {AU[k]} y", 2 * (2 * q(dd) * log(18 / q(e)) + 4 * q("2.04") * q(dd) / q("1.55") * pi / 2), AU[k])
ge("6", "traces", "d <= .435 at b = 7/37", ".435", sqrt(bmax["6"]))
ge("6", "traces", "e >= 15/22 at b = 7/37", emin["6"], F(15, 22))
ge("4", "traces", "d <= .791 at b = 5/8", ".791", sqrt(bmax["4"]))
ge("4", "traces", "e >= 3/13 at b = 5/8", emin["4"], F(3, 13))
ge("5", "traces", "d <= .888 at b = 89/113", ".888", sqrt(bmax["5"]))
ge("5", "traces", "e >= 12/101 at b = 89/113", emin["5"], F(12, 101))
lt("S", "traces", "sum int A U^2 < 29 dy", 2 * (2 * log(18 / q(".917")) + q("2.04") / q("1.55") * 2 * pi), 29)
for k in BANDS:
    le(k, "traces", "||ZUE|| <= sqrt(int A U^2) [E]", sqrt(AU[k]) * Etot[k], ZUE[k])

# -------------------------------------------------------------------------------------------------
# 6. Differentiated Cauchy kernels
# -------------------------------------------------------------------------------------------------
for k in BANDS:
    root = sqrt(q(".93") * q(kcoef[k]) * q(Dw[k]))
    D = q(dist[k])
    cE = q("1.07") * Etot[k]
    le(k, "traces", "c_0", q("1.05") / (2 * pi) * sqrt(8 / D) * (2 / root + cE * (2 * sqrt(pi / 2)).sqrt()), c0[k])
    for n, c in ((1, c1[k]), (2, c2[k])):
        v = 2 * sqrt(4 * (1 + q(F(1, 2 * n + 1)))) / (root * D ** n * D.sqrt()) + 4 * (1 + q(F(1, n))) * sqrt(etamax[k]) * cE / D ** n
        le(k, "traces", f"c_{n}", q("1.01") * fact[n] / (2 * pi) * v, c)

# -------------------------------------------------------------------------------------------------
# 7. Products
# -------------------------------------------------------------------------------------------------
rho = col(["2.6", "4.45", "1.75", "1.5", "1.41", "1.37", None])
Zb = col(["3.2", "4.85", "2.83", "2.6", "2.6", "2.5", "1.82"])
Zmin = col([".036", ".06", ".021", ".0105", ".00525", None, ".029"])
vo = col([24, 29, 14, 15, 15, 10, "5.3"])
rz = col([".125", ".214", ".081", ".071", ".065", q("1.45") * q(".043"), ".041"])
ext = col([240, 300, 210, 230, 162, 120, 63])
Pm = col([32000, 15000, 42000, 87000, 172000, 3700, 10500])
Pb = col([22, 18, 23, 25, 30, 17, 11])
D2 = col([".02667", ".012", ".0392", ".0494", ".0556", ".060", ".0627"])
Uo = col([19, 19, 15, 14, F(56, 3), 16, 8])
Eout = col([14, 14, 11, 10, 14, 12, 6])
Znu = col([11, "19.76", "6.54", "5.13", "4.53", "4.27", 4])
for k in BANDS:
    le(k, "variation", "l_X: sqrt3 n + sqrt2 ||ZUE||/4", sqrt(3) * q(nrm[k]) + sqrt(2) * ZUE[k] / 4, lX[k])
    if k != "S":
        bb = bmin[k]
        le(k, "variation", "p/Y <= rho", sqrt(1 + 16 * q(".219") ** 2 / q(bb)), rho[k])
        # maximum over 0<=Y<=1 of 1.06Y+min(rho,1/Y): at Y=1/rho or Y=1
        le(k, "variation", "Z b_X", amax(q("1.06") / q(rho[k]) + q(rho[k]), q("1.06") + 1), Zb[k])
        le(k, "variation", "Z/nu <= 4/sqrt(b_min)", 4 / sqrt(bb), Znu[k])
        le(k, "variation", "exterior weight b/16+(2.02/204)^2", q(bmax[k]) / 16 + (q("2.02") / 204) ** 2, D2[k])
    if k != "14":
        off = q("3.14") * q("2.1") * lX[k] / q(Zmin[k])
    else:
        lt(k, "variation", "off-exterior square < 7.7^2", q(".118") * (q(".05") / q(".000639") + 77 * log(40) + 138), q("7.7") ** 2)
        off = q("3.14") * (3 * q("6.2") + (1 + q("1.06") + q("1.06") * 4 / 3) * q("7.7") * sqrt(2) * 29)
        lt(k, "variation", "off-exterior product < 3503", off, 3503)
    le(k, "variation", "exterior ||v-E_o||", q(nrm[k]) + q(rz[k]) * sqrt(2) * ZUE[k] / 4, vo[k])
    le(k, "variation", "exterior, three small components", q("3.14") * (3 * q(vo[k]) + q(nrm[k])), ext[k])
    le(k, "variation", "product coefficient of M", off + ext[k], Pm[k])
    le(k, "variation", "product coefficient of B", sqrt(D2[k]) * (q(Uo[k]) + Eout[k] + sqrt(2) * Etot[k]), Pb[k])
    ge(k, "variation", "[U_o] >= (4/3)[E_o]", R(Uo[k]), F(4, 3) * Eout[k])
le("*", "variation", "Z Y a_X: 1.06+1", q("1.06") + 1, "2.1")
lt("S", "variation", "4bp/Y <= 4d sqrt(b+16*.219^2) < .75", 4 * q(F(33, 160)) * sqrt(q(F(33, 160) ** 2) + 16 * q(".219") ** 2), ".75")
le("S", "variation", "Z b_X", q("1.06") + q(".75"), Zb["S"])
le("S", "variation", "exterior weight 1/16+(2.02/204)^2", q(F(1, 16)) + (q("2.02") / 204) ** 2, D2["S"])

# -------------------------------------------------------------------------------------------------
# 8. Second variation of the reduced density.  Inputs are rows of the partial-derivative tables
#    (B0*_3; R0_0..3; R1_0..3; Js_1,Js_2; Jr_2), themselves certified by analytic/borders.py.
# -------------------------------------------------------------------------------------------------
tab = {"3": (1025, (6.1, 23, 182, 2260), (8, 87, 845, 11400), (90, 565), 970),
       "4": (2770, (9, 48, 550, 9200), (9, 127, 1670, 30400), (91, 571), 988),
       "5": (5990, (11, 80, 1170, 24400), (10, 189, 3110, 70800), (92, 577), 1018),
       "10": (9725, (12, 103, 1700, 40210), (11, 229, 4220, 107820), (99, 620), 1235),
       "14": (1540, (8, 17, 177, 2201), (11, 42, 399, 5190), (102, 638), 1317)}
tab["6"] = tab["S"] = tab["3"]
wj = {"3": (".101", ".20", ".37", ".8", 7), "4": (".141", ".40", ".50", "1.20", "9.4"), "5": (".17", ".81", ".60", "1.7", 15),
      "10": (".192", "1.45", ".63", 2, "19.3"), "14": (".202", "2.4", ".66", "1.2", 11)}
wj["6"] = wj["S"] = wj["3"]
zz = col([".76", ".76", "1.20", "2.1", "4.08", "1.63", ".76"])
rzq = col([2, 2, "2.26", "3.2", "5.2", "2.7", 2])
L1Z = col([1700, 1700, 2200, 3320, 6700, 3350, 1700])
last = col([266, 266, 501, 924, 1291, 178, 266])
each = col([2336, 2336, 5636, 12560, 19300, 1373, 2336])
extra = col([131, 131, 330, 724, 1077, 190, 131])
kV = col([6200, 6200, 13600, 29000, 43500, 3800, 6200])
kX = col([360, 360, 475, 660, 790, 228, 360])
kT = col([180, 180, 220, 282, 328, 144, 180])
Zc = col([3150, 3150, 8100, 27500, 71000, 11250, 3150])
Q0 = col([2500, 2500, 7000, 14500, 24000, 3600, 2500])
Vt = col([16500, 20000, 38000, 100000, 215000, 33000, 12000])
metric = col([10, 10, "13.5", "21.5", "39.2", 75, 9])
gam = col([".274", ".274", ".296", ".312", ".322", ".327", ".226"])
for k in BANDS:
    B3, R0, R1, (J1, J2), Jr = tab[k]
    R0, R1 = [q(x) for x in R0], [q(x) for x in R1]
    w0, wZ, w1, w2, w3 = map(q, wj[k])
    le(k, "variation", "load row, coefficient of Z", q("1.001") * J2 + 2 * J1 * q(rzq[k]) + Jr * q(zz[k]), L1Z[k])
    la = R1[2] * w0 + 2 * R1[1] + R1[0] * w2
    le(k, "variation", "R1, unweighted last component", la, last[k])
    le(k, "variation", "R1, each omega^2 term", R1[3] * w0 / 2 + 2 * R1[2] + R1[1] * w2, each[k])
    le(k, "variation", "R1, extra omega*omega_D term", w1 * last[k] + 2 * w2 * (R1[1] * w0 + R1[0]) + w3 * R1[0] * w0, extra[k])
    le(k, "variation", "coefficient of k_V", J2 + R1[2] + 2 * q(each[k]), kV[k])
    le(k, "variation", "coefficient of k_X", J1 + 3 * R1[1], kX[k])
    le(k, "variation", "coefficient of k_T", J1 + R1[1], kT[k])
    le(k, "variation", "coefficient of Z (Y^2 bracket)", L1Z[k] + wZ * (R1[2] + 2 * q(each[k])) + 4 * w1 * R1[1] + R1[0] * w2 + extra[k], Zc[k])
    prev = R0[2] * w0 + 2 * R0[1] + R0[0] * w2
    q0 = 2 * B3 + 2 * (R0[3] * w0 ** 2 / 2 + 2 * R0[2] * w0 + R0[1] * (1 + w0 * w2)) + prev + w1 * prev + 2 * w2 * (R0[1] * w0 + R0[0]) + w3 * R0[0] * w0
    le(k, "variation", "Z^2 bracket", q0, Q0[k])
    le(k, "variation", "second variation, coefficient of l_X", Q0[k] * q(Zb[k]) + q("2.1") * Zc[k] + kX[k], Vt[k])
    if emin[k] is not None:
        e = q(emin[k]) if k != "S" else q(".917")
        if k == "3":
            e = q(".403")
        c94 = q(".094").cos()
        le(k, "variation", "|z(1-z)|/A^2 <= 2(1+e)(1+1/(e cos .094))", 2 * (1 + e) * (1 + 1 / (e * c94)), metric[k])
        le(k, "variation", "gamma on the contours", sqrt(q(".219") ** 2 + q(bmax[k]) / 16), gam[k])
        if k not in ("14",):
            le(k, "variation", "  so |z(1-z)| <= (that) gamma^2 Z^2", q(metric[k]) * q(gam[k]) ** 2, amax(zz[k], ".76"))
ge("3", "charts", "e >= .403 at the top of chart 3", emin["3"], F(403, 1000))
ge("S", "charts", "e >= .917 for d <= 33/160", emin["S"], ".917")

# -------------------------------------------------------------------------------------------------
# 9. Moving base and quadratic remainder in the energy norm
# -------------------------------------------------------------------------------------------------
M1 = col([3.9e7, 3.9e7, 6.7e7, 1.89e8, 4.1e8, 2.67e7, 8.3e6])
M2 = col([4000, 4000, 5060, 7100, 9900, 2450, 2000])
MV = col(["5e-12", "5e-12", "2e-12", "1e-12", "1e-12", "1e-12", "5e-12"])
BV = col(["1.4e-7", "1.4e-7", "1e-7", "5e-8", "5e-8", "5e-8", "2.5e-7"])
lin = col([265, 265, 320, 380, 420, 320, 265])
Qn = col([1.7e7, 1.7e7, 3.4e7, 8.2e7, 1.75e8, 1.33e7, 3.3e6])
for k in BANDS:
    mv, bv = q(MV[k]), q(BV[k])
    m1 = 12 * q(Vt[k]) * lX[k] + kT[k] * q(Pm[k]) + 12 * q(kV[k]) * (Pm[k] * mv + Pb[k] * bv)
    le(k, "variation", "moving base, coefficient of M_V", m1, q(M1[k]))
    le(k, "variation", "moving base, coefficient of B_V", q(kT[k]) * Pb[k], M2[k])
    g = q(Ggain[k]) / tm
    le(k, "variation", "linear estimate H <= lin N", g / (1 - g * (q(M1[k]) * mv + M2[k] * bv)), lin[k])
    qr = (q(Vt[k]) + kT[k]) * 12 * lX[k] / 2 + 12 * q(kV[k]) * (Pm[k] * mv + Pb[k] * bv)
    le(k, "variation", "quadratic remainder in the energy norm", qr, q(Qn[k]))

# -------------------------------------------------------------------------------------------------
# 10. Pointwise estimate
# -------------------------------------------------------------------------------------------------
ab = {"3": ((310, 175, 6, 15), (175, 3)), "4": ((900, 350, 22, 22), (350, 3)), "5": ((3150, 1250, 48, 37), (1250, 4)),
      "10": ((43600, 16700, 82, 50), (16700, 5)), "14": ((33900, 41800, 12, 14), (41800, 5))}
ab["6"] = ab["S"] = ab["3"]
Uc = {"3": (8, 12, 2, 2), "4": (9, 22, 3, 3), "5": (11, 37, 4, 4), "10": (12, 50, 5, 4), "14": (11, 14, 5, 5)}
Uc["6"] = Uc["S"] = Uc["3"]
A1t = col(["10.67", "10.67", 12, "14.67", 16, "14.67", "10.67"])
A0t = col([20, 20, 37, 58, 76, 29, 20])
Up1 = col([715, 715, 817, 1012, 1112, 978, 715])
Up0 = col([1300, 1300, 2405, 3770, 4940, 1885, 1300])
kin = {"3": (".30", ".63", 12), "4": (".37", ".90", None), "5": (".41", "1.18", None), "10": (".43", "1.36", 122), "14": (".436", ".8", 20)}
kin["6"] = kin["S"] = kin["3"]
static2 = col([2500, 2500, 4000, 9000, 14000, 2000, 2500])
cprime = col([1.01e5, 1.01e5, 1.52e5, 3.32e5, 5.22e5, 7.6e4, 1.01e5])
ksc = {"3": (".085", "2.55", ".33", 177), "4": (".052", 4, ".27", 252), "5": (".038", "6.25", ".23", 342),
       "10": (".024", 10, ".205", 467), "14": (".024", 10, ".198", 479), "S": (".22", "1.25", ".40", 106)}
ksc["6"] = ksc["3"]
Pc = col([2.25e6, 2.6e6, 5e6, 1.5e7, 6.5e6, 4.7e6, 1.05e5])
Ac_ = col([182, 182, 270, 360, 470, 480, 110])
Ncut = col([250, 250, 300, 400, 480, 480, 250])
rowb = col([12000, 14000, 18500, 41000, None, None, None])
for k in BANDS:
    (au, av, aE, aup), (bv_, bup) = ab[k]
    cup, cu, cv, cE = Uc[k]
    R1 = [q(x) for x in tab[k][2]]
    w0 = q(wj[k][0])
    wD, wDD, tgt = kin[k]
    wD, wDD = q(wD), q(wDD)
    kinetic = R1[2] * w0 ** 2 / 2 + 2 * R1[1] * w0 * wD + R1[0] * (wD ** 2 + w0 * wDD)
    if tgt:
        lt(k, "pressure", "kinetic part of the u coefficient", kinetic, tgt)
    if k == "5":
        lt(k, "pressure", "u coefficient of the first component", 55 * q("2.5") * 20 + 311 + kinetic, au)
    le(k, "pressure", "change of the slope row 36*static", 36 * q(static2[k]), q(cprime[k]) / q("1.004"))
    A1, A0 = q(A1t[k]), q(A0t[k])
    le(k, "pressure", "U_j: coefficient of T1", F(4, 3) * cup, R(A1t[k]))
    le(k, "pressure", "U_j: coefficient of T0", F(4, 3) * cu + cv + cE, R(A0t[k]))
    le(k, "pressure", "U_j': coefficient of T1", 65 * F(4, 3) * cup + F(4, 3) * cu + cv, Up1[k])
    le(k, "pressure", "U_j': coefficient of T0", 65 * (F(4, 3) * cu + cv + cE), Up0[k])
    et = q(etamax[k])
    T0, T1, T2 = c0[k] * et ** 2, c1[k] * et, q(c2[k])                       # in units of eta^{-5/2} H
    big = amax(A1 * T2 + (Up1[k] + 30 * A1) * T1 + (Up0[k] + 30 * A0) * T0, q("2.02") * (A1 * T2 + Up1[k] * T1 + Up0[k] * T0))
    first = sqrt(F(2, 5)) * big
    other = sqrt(F(2, 5)) * ((q(F(4, 3)) * au + av + aE) * T0 + q(F(4, 3)) * aup * T1) + bv_ * T0 + bup * T1
    if k in ("3", "6", "4", "5"):
        le(k, "pressure", "divided slope row", first + other, rowb[k])
        row = q(rowb[k])
    else:
        fb, wk, P1b, P0b, othb, rowt = {"10": (64400, (23, 133), 47, 560, 2550, 13750), "14": (42800, (23, 129), 42, 123, 1920, 9700),
                                        "S": (4150, (9, 27), "7.5", 38, 16, 910)}[k]
        le(k, "pressure", "radial terms by the first method", first, fb)
        root = sqrt(q(".93") * q(kcoef[k]) * q(Dw[k]))
        D = q(dist[k])
        for n in (0, 1):
            le(k, "pressure", f"kernel for the radial energy, order {n}", q("1.01") / (2 * pi) * 2 * sqrt(4 * (1 + q(F(1, 2 * n + 1)))) / (root * D ** n * D.sqrt()), wk[n])
        P1 = sqrt(F(2, 3)) * amax(cup * wk[1] * et + 95 * cup * wk[0] * et ** 2, q("2.02") * (cup * wk[1] * et + 65 * cup * wk[0] * et ** 2))
        le(k, "pressure", "second method, singular part", P1, P1b)
        A = q(F(4, 3)) * cu + cv if k != "S" else q(20)
        P0 = sqrt(F(2, 5)) * amax(A * T1 + (Up0[k] + 30 * A0) * T0, q("2.02") * (A * T1 + Up0[k] * T0))
        le(k, "pressure", "second method, regular part", P0, P0b)
        le(k, "pressure", "energy terms", other, othb)
        # min(f y^{1/4}, p y^{-3/4}+r y^{1/4}) <= f^{3/4} p^{1/4} + r
        lt(k, "pressure", "interpolated slope row", (q(fb).sqrt() * q(fb).sqrt().sqrt()) * q(P1b).sqrt().sqrt() + P0b + othb, rowt)
        row = q(rowt)
    a, c, f, target = ksc[k]
    mult = (1 / sqrt(a) + sqrt(c) / q(f)) / tm
    lt(k, "pressure", "multiplier solving for slopes and v", mult, target)
    amp = target / (1 - target * q(cprime[k]) * q(MV[k]))
    le(k, "pressure", "pointwise constant P (energy)", amp * row, q(Pc[k]))
    le(k, "pressure", "pointwise constant A (source)", amp, Ac_[k])
    lt(k, "pressure", "Cauchy cut for w: 64/(dist N) < 1", 64 / (q(dist[k]) * Ncut[k]), 1)
    ge(k, "pressure", "  large labels: N c_1 <= P", q(Pc[k]), q(Ncut[k]) * c1[k])

# remainder of the pointwise estimate
rem = col([1e5, 1e5, 2.6e5, 7e5, 1.1e6, 1.3e5, 1e5])
fj = {"3": 10500, "4": 24000, "5": 50000, "10": 72000, "14": 8400}
wT = {"3": "3.4", "4": 4, "5": "4.4", "10": "4.5", "14": "4.5"}
oth = {"3": 1.25e5, "4": 3.5e5, "5": 8e5, "10": 1.2e6, "14": 1.6e5}
for k in ("3", "4", "5", "10", "14"):
    R1 = [q(x) for x in tab[k][2]]
    w0, wDD = q(wj[k][0]), q(kin[k][1])
    lt(k, "pressure", "remainder, radial component", (R1[2] * 144 * w0 + 2 * R1[1] * 12 * q(wT[k]) + R1[0] * wDD * 64) / 2, fj[k])


def neutral(N0, N1, S0, S1, S2, S3):
    """Taylor cost of the D- and q-derivatives of N(q)/S for |u|<=8, |v|<=1 (units y^{1/4} M^2).
    N0, N1 bound N and its first derivative; the second and third are at most 8.5 and 52; Sj bounds the j-th derivative of 1/S."""
    N0, N1, S0, S1, S2, S3 = map(q, (N0, N1, S0, S1, S2, S3))
    N2, N3 = q("8.5"), q(52)
    return amax((64 * N0 * S3 + 16 * N1 * S2 + N2 * S1) / 2, (64 * N1 * S2 + 16 * N2 * S1 + N3 * S0) / 2)


for k, par, tgt in (("3", ("3.31", "13.51", "1.034", "3.08", "18.1", 157), 21000), ("4", ("2.2", 8, "1.26", "4.25", 32, 350), 50000),
                    ("5", ("2.5", 9, "1.69", "6.4", 55, 752), 70000), ("10", (4, "13.2", "2.39", "9.21", 86, 1300), 180000),
                    ("14", (5, "16.1", "3.1", "6.18", 18, 84), 17000)):
    lt(k, "pressure", "remainder, neutral term", neutral(*par), tgt)
le("3", "pressure", "remainder, other components", q(16000) + 930 * 72 + 86 * q("4.5") + 21000, q(oth["3"]))
le("4", "pressure", "remainder, other components", q(2530) * 72 + 71 * q("4.5") + 50000 + 60000, q(oth["4"]))
le("5", "pressure", "remainder, other components", q(5460) * 72 + 71 * q("4.5") + 7e4 + 2.3e5, q(oth["5"]))
le("10", "pressure", "remainder, other components", q(8655) * 72 + 71 * q("4.5") + 1.8e5 + 2.31e5, q(oth["10"]))
le("14", "pressure", "remainder, other components", q(1485) * 72 + 71 * q("4.5") + 1.7e4 + 1.8e4, q(oth["14"]))
t = (q(107820) * 144 * q(".192") ** 2 / 2 + 8440 * 12 * q(".192") * q("4.5") + 229 * (q("4.5") ** 2 + q(".192") * q("1.36") * 64)) / 2
lt("10", "pressure", "remainder, kinetic terms < 192000", t, 192000)
for k in BANDS:
    s = "3" if k in ("6", "S") else k
    D, et = q(dist[k]), q(etamax[k])
    fac = amax(1 / D + 30 * et, q("2.02") / D)
    le(k, "pressure", "remainder constant (F_0 + F_1 + F_2 parts)", fac * fj[s] + 2 * q(oth[s]) * et, q(rem[k]))

# -------------------------------------------------------------------------------------------------
# 11. Exterior estimates
# -------------------------------------------------------------------------------------------------
le("*", "lift", "sup nu constants", q("2.02") / 204, ".01")
le("*", "lift", "source weights (2,o)", sqrt(2 * q("2.02") ** 3 / (3 * q(204) ** 3)), ".00083")
le("*", "lift", "source weights (inf,o)", sqrt(q("2.02") ** 3 / (3 * q(204) ** 3)), ".00059")
le("*", "lift", "int nu, square root", sqrt(q("2.02") / 204), ".101")
le("*", "lift", "int nu, doubled", sqrt(q("4.04") / 204), ".143")
for k, bb, vals in (("3", ".135", (".0062", ".0044", "7.5")), ("6", ".041", (".021", ".015", 25)), ("10", ".782", (".0011", ".00076", "1.28")),
                    ("14", ".88", (".00095", ".00068", "1.14")), ("S", 1, (".00083", ".00059", 1))):
    for x, v in zip((".00083", ".00059", 1), vals):
        le(k, "lift", "starting sources divided by b", R(x) / R(bb), R(v))
cZ = col(["1.13", "1.06", "1.22", "1.37", "1.42", "1.45", "1.014"])
for k in BANDS:
    lt(k, "lift", "load part of k^o absorbed: < 1", 2 * q("1.42") * q(cZ[k]) * q(Znu[k]) ** 2 * q(".00059"), 1)
Rc = {"3": (8000, 160, 7), "6": (20500, 160, 18), "4": (8000, 200, 7), "5": (8400, 200, 8), "10": (10200, 210, 9), "14": (2500, 80, "2.2"), "S": (6000, 160, 7)}
for k, (cn, ck, q7) in Rc.items():
    lt(k, "lift", "exterior error coefficient", cn * q(".00083") + ck * sqrt(2) * q(".001"), q7)
for k, v, tgt in (("3", q(".06") * q(".8") / q("1.3") * q(".4"), ".0147"), ("4", q(".053") * q(".8") / q("1.3") * q(".4"), ".013"),
                  ("5", q(".048") * q(".78") / q("1.23") * q(".4"), ".01217"), ("14", q(".041") * q(".65") / q("1.25") * q(".35"), ".00746")):
    gt(k, "lift", "lower bound W_c d_2", v, tgt)
ge("10", "lift", "lower bound W_c d_2", R(".044") * R(".70") / R("1.25") * R(".375"), R(".00924"))
quadI = {"3": (".012", 1200, 300, 4000), "6": (".012", 1200, 300, 7000), "4": (".011", 1400, 350, 4300), "5": (".0105", 1450, 360, 4600),
         "10": (".0079", 1450, 450, 5900), "14": (".0061", 1700, 550, 3200), "S": (".012", 1200, 300, 4000)}
trans = sqrt(q(408) / q("1.95")) * sqrt(261)
le("*", "lift", "transition contribution <= 245", trans, 245)
for k, (kap, C1, C2, Xm) in quadI.items():
    # kappa I^2 <= 11500 M^2 + (S+1e-6 I)(3I+1400M),  S = S_2+q7 M,  implies I <= C1 M + C2 S:
    # at I = C1 M + C2 S the difference (left-right) has non-negative coefficients in M^2, MS, S^2 and it is increasing beyond.
    kap, eps = q(kap), q("1e-6")
    mm = (kap - 3 * eps) * C1 ** 2 - eps * 1400 * C1 - 11500
    ms = (kap - 3 * eps) * 2 * C1 * C2 - eps * 1400 * C2 - 3 * C1 - 1400
    ss = (kap - 3 * eps) * C2 ** 2 - 3 * C2
    gt(k, "lift", "integral bound: M^2 coefficient", mm, 0)
    gt(k, "lift", "integral bound: S M coefficient", ms, 0)
    gt(k, "lift", "integral bound: S^2 coefficient", ss, 0)
    le(k, "lift", "X <= Xm M + C2 S_2", C1 + C2 * q(Rc[k][2]) + 245, Xm)
le("*", "trace", "sqrt(8*1.1*1.01/(pi .96^2)) <= 2", sqrt(8 * q("1.1") * q("1.01") / (pi * q(".96") ** 2)), 2)
le("*", "trace", ".501 sqrt(204/(1.95*7)) <= 2", q(".501") * sqrt(q(204) / (q("1.95") * 7)), 2)
dl = q(".02")
le("3", "trace", "B: coefficient of X", 18 * q("2.2") * q(".15") + 2, 9)
le("3", "trace", "B: coefficient of M", 18 * (12200 * dl + q("2.2") * 125) + 3 * sqrt(110) * dl, 11000)
le("3", "trace", "B: coefficient of S_2", q("19.8"), 25)
le("3", "trace", "B: coefficient of S_c", 18 * (q(".04") + q("4.4")), 85)
le("6", "trace", "B: angular row coefficient", 2 * q(18000) + q(F(4, 7)) * 13, 36100)
le("6", "trace", "B: radial row coefficient", q(2) * 200 + q("6.5"), 410)
le("6", "trace", "B: coefficient of M", 18 * (36100 * dl + q("2.2") * 410) + 3 * sqrt(110) * dl, 30000)
le("4", "exterior", "p^2-weighted energy: H_c", 2 * (20 * q("4.74") + 180 + q("2.07") * sqrt(1768) * 60), 11500)
le("5", "exterior", "p^2-weighted energy: H_c", 2 * (q(120) + 190 + q("2.07") * sqrt(3434) * 60), 16000)
le("5", "exterior", "  times kernel 6 <= 1e5", 6 * 16000, 1e5)
E1t = quad(lambda z: (-z * z).exp() / z, 1, 6) + gtail(1, 6)
ker = q("1.04") / pi * (1 + log(1 / q(".00068")) + E1t)
lt("4", "exterior", "Gaussian Cauchy kernel < 3", ker, 3)
lt("4", "exterior", "  2 edges: 11500*3*2 <= 1e5", q(11500) * 3 * 2, 1e5)
for k, c, lead, inner, tgt in (("4", 19, (20, 2, 2, 0), (12, 2, 1, ".17"), (900, 100, 55, 12)), ("5", 21, (21, 2, 2, 0), (13, 2, 1, ".17"), (950, 100, 55, 12))):
    for nm, a, b_, extra_, T in zip(("M", "S_c", "S_inf", "D_H"), lead, inner, (32, 0, 0, 2), tgt):
        le(k, "exterior", f"B: coefficient of {nm}", c * (q(a) * dl + q("2.1") * q(b_)) + q(extra_) * (dl if nm == "M" else 1), T)


def bandB(k, c, n1, n2, root, L, C, A0c, sq, cR, cK, lim, w_, d0, dd2):
    """Uniform exterior estimate on a band of heights; returns the function (m,h,X,S_inf,S_c,B_V,delta) -> bound."""
    le(k, "exterior", "weighted energy on exterior curves", 4 * sqrt(q(n1) ** 2 + q(n2) ** 2) / q(root), c)
    le(k, "exterior", "  divided by sqrt 3", c / sqrt(3), w_)
    le(k, "exterior", "norm of 1 on the complementary part", 3 * sqrt(q(408) * L / q("1.95")), C)
    L = q(L)

    def f(m, h, X, Sinf, Sc, BVo, delta):
        Ds = Sinf + (q(cR) * q(".00059") / (L * L.sqrt()) + cK * BVo) * m + 2 * (q(lim) * m + Sc) / (L ** 3 * L.sqrt())
        B = C * m + 2 * (c * h * X).sqrt() / delta + A0c * (2 * Ds + q("2.2") / delta * (Ds + q(dd2) * (q(w_) / 2 * h * X).sqrt()))
        return Ds, B
    return f


# -------------------------------------------------------------------------------------------------
# 12. Newton iteration: strip schedule and induction
# -------------------------------------------------------------------------------------------------
def geometric(k, ratio, eta, delta, gap, tau0, tau_end, kap, g, N0, A0, S, H, M, X, B, stepB, flux, hc=None, jets=None, out=None, uniq=None, Xs=300, weights=(1, 2)):
    """Bands 3, 6, 4, 5.  c_0=1, c_{n+1}=kap g^n c_n^2; H_n<=H c_n, M_n<=M c_n, X_n<=X c_n, B_n<=B r^n c_n."""
    ge(k, "newton", "final strip height", R(tau0) - (9 * R(eta) / 8 + R(delta) + R(gap)) * F(ratio, ratio - 1), R(tau_end))
    r, eta, delta, gap = q(ratio), q(eta), q(delta), q(gap)
    kap, H, M, X, B = map(q, (kap, H, M, X, B))
    P, Ac, Xm = q(Pc[k]), q(Ac_[k]), q(quadI[k][3])
    pw = lambda e: 1 / (e ** 2 * e.sqrt())
    h0 = q(lin[k]) * q(N0)
    le(k, "newton", "step 0: energy", h0, H)
    m0 = P * pw(eta) * h0 + Ac * q(A0)
    le(k, "newton", "step 0: pointwise", m0, M)
    x0 = Xm * m0 + Xs * q(S[0])
    le(k, "newton", "step 0: exterior integral", x0, X)
    le(k, "newton", "step 0: exterior supremum", stepB(x0, m0, h0, *map(q, S)) / delta, B)
    le(k, "newton", "g kap <= 1", g * kap, 1)
    le(k, "newton", "s^{5/2} <= g", r ** 2 * r.sqrt(), g)
    # sums: g^n c_n <= (g kap)^{2^n - 1}/... ; use c_{n+1} <= kap c_n (since g^n c_n <= 1)
    def tot(w):
        c, sm = q(1), q(0)
        for n in range(5):
            sm += w ** n * c
            c = kap * q(g) ** n * c * c
        return sm + w ** 5 * c / (1 - w * kap)
    h1 = q(lin[k]) * q(Qn[k]) * M * H
    m1 = P * pw(eta / r) * h1 + Ac * q(rem[k]) / (delta + gap + eta / r) * M ** 2
    a, bq, cc = map(q, flux)
    s2, si, sc = a * M ** 2 + bq * M * X, a * M ** 2 + bq * M * B, cc * M ** 2
    x1 = Xm * m1 + Xs * s2
    b1 = stepB(x1, m1, h1, s2, si, sc) / (delta / r)
    le(k, "newton", "step n+1: energy", h1, kap * H)
    le(k, "newton", "step n+1: pointwise", m1, kap * M)
    le(k, "newton", "step n+1: exterior integral", x1, kap * X)
    le(k, "newton", "step n+1: exterior supremum", b1, kap * B * r)
    if out:
        for nm, v, t in zip(("energy", "pointwise", "exterior integral", "exterior supremum"), (h1, m1, x1, b1), out):
            le(k, "newton", f"  printed value, {nm}", v, t)
    le(k, "newton", "accumulated M within its allowance", M * tot(q(1)), MV[k])
    le(k, "newton", "accumulated B within its allowance", B * tot(r), BV[k])
    lt(k, "newton", "second radial derivatives of the base", 16 * M * tot(r ** 2) / (q(dist[k]) * delta) ** 2, jets[0])
    for nm, v, t in zip("HMXB", (H * tot(q(1)), M * tot(q(1)), X * tot(q(1)), B * tot(r)), jets[1]):
        lt(k, "newton", f"limit bound {nm}", v, t)
    lt(k, "newton", "local uniqueness: contraction < 1", q(lin[k]) * q(Qn[k]) * q(uniq), 1)


std = lambda X, M_, H_, S2, Si, Sc, cM: 9 * X + cM * M_ + 25 * S2 + 85 * Sc + Si
geometric("3", 3, ".010", ".003", ".001", ".076", ".053125", "2e-4", 27, "2.05e-29", "2.1e-18", ("1.4e-20", "1e-20", "1.6e-17"),
          "5.5e-27", "1.8e-15", "7.5e-12", "3.2e-8", lambda x, m, h, s2, si, sc: std(x, m, h, s2, si, sc, 11000), (3e4, 400, 1.5e6),
          jets=("5e-8", ("5.6e-27", "2e-15", "7.6e-12", "3.3e-8")), out=("4.47e-32", "1.65e-19", "6.7e-16", "8e-12"), uniq="1.8e-10")
geometric("6", 4, ".012", ".004", ".0005", ".076", ".052", "3e-4", 32, "2.05e-29", "2.1e-18", ("5e-20", "4e-20", "5.1e-17"),
          "5.5e-27", "1.6e-15", "1.2e-11", "4.1e-8", lambda x, m, h, s2, si, sc: std(x, m, h, s2, si, sc, 30000), (5e4, 400, 5e6),
          jets=("1e-7", ("5.6e-27", "1.7e-15", "1.3e-11", "4.2e-8")), out=("4e-32", "2.3e-19", "1.62e-15", "2.2e-11"), uniq="1.8e-10")
DH = lambda cM: (lambda x, m, h, s2, si, sc: 12 * (x * q(1e5) * h).sqrt() + cM * m + 100 * sc + 55 * si)
geometric("4", 4, ".014", ".004", ".0005", ".077", ".05", ".001", 32, "2.05e-29", "2.1e-18", ("1.4e-20", "1e-20", "1.6e-17"),
          "6.7e-27", "2.2e-15", "9.7e-12", "6e-10", DH(900), (4e4, 300, 1.5e6),
          jets=("4.8e-8", ("6.8e-27", "2.25e-15", "1e-11", "6.1e-10")), out=("1.61e-31", "1.22e-18", "5.3e-15", "1.11e-12"), uniq="8e-11", Xs=350)
geometric("5", 4, ".0155", ".00225", ".0005", ".077", ".05", ".006", 32, "2.05e-29", "2.1e-18", ("1.4e-20", "1e-20", "1.6e-17"),
          "8e-27", "5e-15", "2.4e-11", "2.2e-9", DH(950), (1e5, 360, 1.8e6),
          jets=("6.4e-7", ("8.1e-27", "5.1e-15", "2.5e-11", "2.3e-9")), out=("1.25e-30", "2.18e-17", "1.01e-13", "3.69e-11"), uniq="2e-11", Xs=360)

fS = bandB("S", 27, "5.3", "3.67", 1, 32, 250, 18, None, 6000, 160, 2000, 16, None, ".291")
f10 = bandB("10", 74, 15, "6.2", ".884", 128, 500, 23, None, 10200, 210, 10200, 44, None, ".271")
f14 = bandB("14", 51, 10, "6.2", ".938", 128, 500, 25, None, 2500, 80, 2500, 30, None, ".271")


def banded(k, s, eta, delta, gap, lend, tend, kap, g, N0, A0, h, m, Xf, Bf, Bshow, Sfr, f, flux, sums, jets, printed, lims, uniq, Xs):
    """Bands 10, 14 and S.  h_n=h c_n, m_n=m c_n, X_n<=Xf m_n, B_n<=Bf s^n m_n, exterior sources <= Sfr m_n."""
    le(k, "newton", "lower end of the height band", F(3, 64) + R(delta) * s / (s - 1), R(lend))
    ge(k, "newton", "upper end of the height band", R(".077") - (9 * R(eta) / 8 + R(delta) + R(gap)) * s / (s - 1), R(tend))
    s, eta, delta, gap, kap, h, m = map(q, (s, eta, delta, gap, kap, h, m))
    lt(k, "newton", "band stays open", q(lend), q(tend))
    P, Ac, Xm = q(Pc[k]), q(Ac_[k]), q(quadI[k][3])
    pw = lambda e: 1 / (e ** 2 * e.sqrt())
    lt(k, "newton", "step 0: energy", q(lin[k]) * q(N0), h)
    lt(k, "newton", "step 0: pointwise", P * pw(eta) * h + Ac * q(A0), printed[0])
    le(k, "newton", "step 0: pointwise within m_0", printed[0], m)
    le(k, "newton", "each step: exterior integral", Xm + Xs * q(Sfr[0]), Xf)
    Ds, B = f(q(1), h / m, q(Xf), q(Sfr[1]), q(Sfr[2]), q(BVo[k]), delta)
    lt(k, "newton", "each step: D_*/m", Ds, printed[1])
    lt(k, "newton", "each step: exterior supremum", B, Bshow)
    le(k, "newton", "  within the allowance", Bshow, Bf)
    le(k, "newton", "s^{5/2} <= g", s ** 2 * s.sqrt(), g)
    lt(k, "newton", "g kap < 1", g * kap, 1)

    def tot(w):
        c, sm = q(1), q(0)
        for n in range(6):
            sm += w ** n * c
            c = kap * q(g) ** n * c * c
        return sm + w ** 6 * c / (1 - w * kap)
    for j, t in sums:
        lt(k, "newton", f"sum s^({j}n) c_n", tot(s ** j), t)
    lt(k, "newton", "second radial derivatives of the base", 16 * tot(s ** 2) * m / (q(dist[k]) * delta) ** 2, jets)
    le(k, "newton", "accumulated M within its allowance", m * tot(q(1)), MV[k])
    le(k, "newton", "accumulated B within its allowance", Bf * m * tot(s), BV[k])
    a, bq, cc = map(q, flux)
    # sources at the next step, relative to m_{n+1} = kap g^n m c_n^2  (they grow at most like s^n <= g^n)
    le(k, "newton", "next sources: S_2", (a + bq * Xf) * m / kap, Sfr[0])
    le(k, "newton", "next sources: S_inf", (a + bq * Bf) * m / kap, Sfr[1])
    le(k, "newton", "next sources: S_c", cc * m / kap, Sfr[2])
    h1 = q(lin[k]) * q(Qn[k]) * m * h
    m1 = P * pw(eta / s) * h1 + Ac * q(rem[k]) / (eta / s) * m ** 2
    lt(k, "newton", "step n+1: energy", h1, printed[2])
    lt(k, "newton", "step n+1: energy within h_{n+1}", h1, kap * h)
    lt(k, "newton", "step n+1: pointwise", m1, printed[3])
    lt(k, "newton", "step n+1: pointwise within m_{n+1}", m1, kap * m)
    for nm, v, t in zip("HMXB", (h * tot(q(1)), m * tot(q(1)), Xf * m * tot(q(1)), Bf * m * tot(s)), lims):
        lt(k, "newton", f"limit bound {nm}", v, t)
    lt(k, "newton", "local uniqueness: contraction < 1", q(lin[k]) * q(Qn[k]) * q(uniq), 1)


BVo = {"10": "1e-7", "14": "1e-7", "S": "1e-7"}
banded("10", F(5, 2), ".0114", ".00237", ".00025", ".050825", ".05125", ".07", 10, "2.65e-28", "3.1e-17", "1.12e-25", "7.2e-14", 6000, 1000, 640,
       (".001", ".001", ".001"), f10, (2.2e5, 600, 2.3e6), ((0, "1.074"), (1, "1.198"), (2, "1.593")), "1.7e-5",
       ("6.71e-14", ".0061", "5.93e-28", "3.34e-15"), ("1.21e-25", "7.8e-14", "4.7e-10", "9e-11"), "1e-11", 450)
banded("14", F(5, 2), ".0114", ".00237", ".00025", ".050825", ".05125", ".07", 10, "1.85e-27", "4.2e-17", "6e-25", "2.4e-13", 3300, 1000, 580,
       (".002", ".002", ".01"), f14, (32000, 220, 3e5), ((0, "1.074"), (1, "1.198"), (2, "1.593")), "5.6e-5",
       ("2.24e-13", ".0033", "6.13e-28", "2.85e-15"), ("6.46e-25", "2.6e-13", "8.6e-10", "2.9e-10"), "1e-10", 550)
banded("S", F(7, 2), ".012", ".0038", ".0003", ".052195", ".05236", ".024", 23, "3.55e-25", "5.05e-16", "1e-22", "7.5e-13", 4200, 1500, 730,
       (".001", ".001", ".001"), fS, (5e4, 400, 5e6), ((0, "1.025"), (2, "1.345")), "1.5e-5",
       ("7.22e-13", ".043", "6.56e-26", "1.2e-14"), ("1.03e-22", "8e-13", "3.3e-9", "1.6e-9"), "2e-10", 300)

# -------------------------------------------------------------------------------------------------
# 13. The certified residuals are inside the tolerances used at step 0
# -------------------------------------------------------------------------------------------------
cert = {"3": ("3.63e-30", "2.05e-19", "2e-29", "2e-18"), "4": ("5.60e-30", "2.56e-19", "2e-29", "2e-18"), "5": ("6.17e-30", "2.28e-19", "2e-29", "2e-18"),
        "10": ("1.369e-28", "3.39e-19", "2.6e-28", "3e-17"), "14": ("1.241e-27", "5.21e-18", "1.8e-27", "4e-17")}
for k, (n, s, tn, ts) in cert.items():
    lt(k, "residual", "certified energy norm of the residual (rounded up)", n, tn)
    lt(k, "residual", "certified supremum of the residual (rounded up)", s, ts)
for c, n, s in (("A", "1.80e-27", "8.30e-19"), ("B", "6.51e-26", "4.32e-19"), ("C", "2.43e-28", "3.10e-21"), ("D", "1.67e-30", "1.17e-24"), ("E", "8.50e-28", "1.47e-23"),
                ("F", "5.81e-30", "1.42e-26"), ("G", "1.25e-28", "2.49e-29"), ("H", "4.27e-27", "8.33e-29"), ("I", "5.47e-26", "1.24e-28"), ("T", "6.845e-27", "9.794e-29")):
    lt("S", "residual", f"chart {c}: scaled energy norm", n, "3.5e-25")
    lt("S", "residual", f"chart {c}: supremum", s, "5e-16")

n = len(rows)
by = {b: sum(1 for r in rows if r[0] == b) for b in ("*",) + BANDS}
print("inequalities per band:", ", ".join(f"{'common' if b == '*' else b}: {c}" for b, c in by.items()))
print(f"{n - len(failed)} of {n} inequalities certified")
sys.exit(1 if failed else 0)
