"""Does the archive's cleared polynomial reproduce the physical trans-field force computed directly from Maxwell's equations?

Left: r_D from maxwell.py (F built in Kerr coordinates, J^b = nabla_a F^{ab}, transfield force scaled by s R^2/Sigma).
Right: -b rho^2/(h0^2 (1-bX)(1-X)(w sigma D_c)^3) p G,  with G from the archive's trial/cleared.py or trial/physical.py.
"""
import sys, os, importlib.util
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from maxwell import *
def load(path, name, extra):
    sys.path.insert(0, extra); spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
root, ch, seed, npt = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
stage = ch if ch in MID else ('8' if ch in 'AB' else '9')
mod = load(f'{root}/stage{stage}/trial/{"cleared" if ch in MID else "physical"}.py', 'cleared', f'{root}/stage{stage}/numerical')
ctx.prec = 512; T = open_chart(root, ch); ctx.prec = int(1.3*T.m)+400
rng = random.Random(f'{seed}-{ch}'); worst = 0; big = 0; big2 = 0
z = Fr(rng.randrange(1, 1001), 1000) if ch == 'T' else Fr(rng.randrange(-1000, 1001), 1000)
def rows_at(fld, v, y, i):
    """the twelve inputs, from my own reader of the trial data"""
    if fld.moebius:
        w1 = 1+3*v; U = fld.jets(4*v/w1, y, i); W = U['V']; wv = 4/w1**2; wvv = -24/w1**3
        V = {(0, 0): W[0, 0], (0, 1): W[0, 1], (0, 2): W[0, 2], (1, 0): wv*W[1, 0], (1, 1): wv*W[1, 1],
             (2, 0): wv*wv*W[2, 0]+wvv*W[1, 0]}
    else: U = fld.jets(v, y, i); V = U['V']
    s = fld.t.s
    th = lambda k: v/s*V[1, k]; th2 = lambda k: v/s**2*V[1, k]+v*v/s**2*V[2, k]
    val = lambda f: f(0); wv_ = lambda f: f(0)+y/2*f(1); tv_ = lambda f: (3/y*f(1)+f(2))/4      # w=(1+d_l)f, T=d_p w
    V0 = lambda k: V[0, k]; B = lambda k: 2*V0(k)+th(k); J = lambda k: 2*V0(k)+3*th(k)+th2(k)
    u, e = (lambda k: U['u'][k]), (lambda k: U['end'][k])
    return [val(u), wv_(u), tv_(u), val(V0), wv_(V0), tv_(V0), val(B), wv_(B), val(J), val(e), wv_(e), tv_(e)]
fld = field_at(T, ch, z); b = fld.b
for n in range(npt):
    i = len(T.deg)-1-rng.choice([0, 1, 2, 4, 8]) if len(T.deg) > 9 else rng.randrange(1, len(T.deg))
    y = q(T.edges[i]+(T.edges[i+1]-T.edges[i])*Fr(rng.randrange(1, 1000), 1000)); v = q(Fr(rng.randrange(1, 1000), 1000))
    rD = forces(fld, v, y, i)['rD']
    r12 = rows_at(fld, v, y, i); X = v**8; p = y*y; h0 = (1+b)/2
    G = mod.poly(b, X, p, *r12); D = mod.make_loads(b, p, r12[0], r12[1], r12[2], r12[9], r12[10], r12[11])[0]
    k = b if not fld.physical else b*0+1
    F = 1+k*(r12[0]+X*X*r12[3]); w = 1+k*(r12[1]+X*X*r12[4]); t = p*F; sig = 1+b*X*X*(1-t)**2; rho = 1+b*X*X
    pref = -(1 if fld.physical else b)*rho**2/(h0**2*(1-b*X)*(1-X)*(w*sig*D)**3)
    val = pref*p*G; d = float(abs(val-rD).upper()); m = float(abs(rD).lower())
    big = max(big, float(abs(rD).upper())); worst = max(worst, d); big2 = max(big2, d/m if m > 0 else 0)
print(json.dumps(dict(chart=ch, points=npt, largest_rD=big, worst_absolute_difference=worst, worst_relative_difference=big2)))
