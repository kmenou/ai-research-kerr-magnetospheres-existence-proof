"""Size of the weighted residual norm N on the two shifted contours, estimated by stratified sampling.

N^2 = sum over the two contours of  int int  p A Z^2 |r_D|^2 dxi dl ,  l = log p,  zeta = xi + i tau H_j(xi).
This is NOT a proof: it is an independent estimate of the quantity that the archive bounds rigorously, made with my own
reader of the trial data and contours typed from the manuscript.  The estimate must lie below the certified bound.
Also reports the largest sampled y^(-1/4)|r_D|.
usage: norm_check.py ROOT CHART TAU SEED NY NX
"""
import sys, os, importlib.util, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from maxwell import *
from specs import SPEC
import numpy as np
root, ch, tau, seed, NY, NX = sys.argv[1], sys.argv[2], Fr(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
stage = ch if ch in MID else ('8' if ch in 'AB' else '9')
kind = 'cleared' if ch in MID else 'physical'
sys.path.insert(0, f'{root}/stage{stage}/numerical')
spec = importlib.util.spec_from_file_location('num', f'{root}/stage{stage}/trial/{kind}.py'); mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
ctx.prec = 512; T = open_chart(root, ch); m = T.m; ctx.prec = int(1.35*m)+420
rng = random.Random(f'{seed}-{ch}')
z = Fr(rng.randrange(1, 1001), 1000) if ch == 'T' else Fr(rng.randrange(-1000, 1001), 1000)
fld = field_at(T, ch, z); b = fld.b; d = b.sqrt(); e = (1-b)/(1+b); a = 2*d/(1+b); rp = 1+e; h0 = (1+b)/2; s8 = T.s
rows = SPEC[ch if ch in SPEC else 'A']['rows']; I = acb(0, 1)
# radial nodes: strata in x = exp(-xi), refined near infinity so that Z is resolved at small labels
cuts = [Fr(0)]+[Fr(1, 2**k) for k in range(20, 5, -2)]+[Fr(k, 32) for k in range(1, 33)]
nodes = []
for lo, hi in zip(cuts, cuts[1:]):
    n = NX if hi > Fr(1, 32) else 2
    for k in range(n): nodes.append((q(lo+(hi-lo)*(k+Fr(rng.randrange(1, 1000), 1000))/n), float((hi-lo)/n)))
cont = []
for j in rows:
    for x, wt in nodes:
        xi = -x.log(); tr = e*xi.sinh(); jj = q(j); H = (tr*tr-jj*jj)/(tr*tr+jj*jj); zeta = acb(xi, q(tau)*H)
        r = 1+e*zeta.cosh(); R = r*r+a*a; al = e*zeta.sinh()/R; v = (rp/r).root(8 if s8 == 8 else 8)
        cont.append((v, float(abs(al))/float(x), float(x), wt))
nx = len(cont)
def radial(v):
    """T_k and derivatives in v of the stored radial basis at v"""
    if s8 == 16: raise SystemExit('s=16 not used')
    if fld.moebius:
        w1 = 1+3*v; w = 4*v/w1; wv = 4/w1**2; wvv = -24/w1**3
    else: w, wv, wvv = v, acb(1), acb(0)
    c = cheb(2*w-1, m-2); return c[0], [2*t*wv for t in c[1]], [4*t2*wv*wv+2*t1*wvv for t1, t2 in zip(c[1], c[2])]
RB = [radial(v) for v, *_ in cont]
RM = [acb_mat(m-1, nx, [RB[k][dd][c] for c in range(m-1) for k in range(nx)]) for dd in range(3)]
g = getattr(fld, 'f', None)
tot = 0.0; sup = 0.0; per = []
s = T.s
for i in range(len(T.deg)):
    if i < len(T.deg)-16: continue                                              # smaller labels contribute at most like p
    co = T.coefficients(i, fld.spin); n = T.deg[i]; l, rr = T.edges[i], T.edges[i+1]; kk = q(2/(rr-l))
    ys = [l+(rr-l)*(k+Fr(rng.randrange(1, 1000), 1000))/NY for k in range(NY)]
    C = acb_mat(n+1, m, [acb(co[j][c])*(g if g is not None else 1) for j in range(n+1) for c in range(m)])
    AB = [cheb(q((2*y-l-rr)/(rr-l)), n) for y in ys]
    AM = [acb_mat(NY, n+1, [acb(kk**dd*AB[t][dd][j]) for t in range(NY) for j in range(n+1)]) for dd in range(3)]
    col = [A*C for A in AM]                                                     # NY x m : value, d/dy, d2/dy2
    Vc = [acb_mat(NY, m-1, [col[dd][t, c] for t in range(NY) for c in range(1, m)]) for dd in range(3)]
    V = {(r_, dd): Vc[dd]*RM[r_] for r_ in range(3) for dd in range(3)}
    acc = 0.0
    for t, y in enumerate(ys):
        yq = q(y); p = yq*yq
        f3 = lambda F: [F[0], F[0]+yq/2*F[1], (3/yq*F[1]+F[2])/4]               # f, w=(1+d_l)f, T=d_p w
        u = f3([col[dd][t, 0].real for dd in range(3)]); en = f3([sum((col[dd][t, c].real for c in range(m)), arb(0)) for dd in range(3)])
        D = mod.make_loads(b, p, *u, *en)[0]; k = b if not fld.physical else arb(1)
        for kx, (v, ax, x, wt) in enumerate(cont):
            V0 = [V[0, dd][t, kx] for dd in range(3)]; V1 = [V[1, dd][t, kx] for dd in range(3)]; V2 = [V[2, dd][t, kx] for dd in range(3)]
            th = [v/s*w for w in V1]; th2 = [v/s**2*w1+v*v/s**2*w2 for w1, w2 in zip(V1, V2)]
            Bq = [2*o+t1 for o, t1 in zip(V0, th)]; Jq = [2*o+3*t1+t2 for o, t1, t2 in zip(V0, th, th2)]
            Vr, Br, Jr = f3(V0), f3(Bq), f3(Jq); X = v**8
            G = mod.poly(b, X, p, *u, Vr[0], Vr[1], Vr[2], Br[0], Br[1], Jr[0], *en)
            F = 1+k*(u[0]+X*X*Vr[0]); w = 1+k*(u[1]+X*X*Vr[1]); tt = p*F; sig = 1+b*X*X*(1-tt)**2; rho = 1+b*X*X
            rD = float(abs((1 if fld.physical else b)*rho**2/(h0**2*(1-b*X)*(1-X)*(w*sig*D)**3)*p*G).mid())
            A = ax*x; Z2 = A*A/(A*A+float(b)*float(p)/16)
            acc += wt*ax*Z2*rD**2*float(p)*2/float(y)*float((rr-l)/NY)          # dxi = dx/x, dl = 2 dy/y
            sup = max(sup, rD/float(y)**.25)
    tot += acc; per.append(math.sqrt(acc))
print(json.dumps(dict(chart=ch, spin_coordinate=str(z), tau=float(tau), samples=nx*NY*len(per), estimated_N=math.sqrt(tot), sampled_sup=sup, largest_panel_parts=[float('%.2e' % w) for w in per[-6:]])))
