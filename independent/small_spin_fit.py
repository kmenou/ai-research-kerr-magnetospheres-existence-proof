"""Small-spin expansion of the normalised power from the finite-spin trial fields, against the published series
  1 + 0.34588327 x^2 - 0.70309718 x^4 + 0.0483269(2) |x|^5 + [0.1837383(5) - 0.0027081(2) log|x|] x^6 + ...   (x = 2 M Omega_H = d)
(Camilloni et al. 2022).  c2 is fixed to its closed form (4/5)(67-6 pi^2)/18; the rest is a linear least-squares fit.
usage: small_spin_fit.py DIR dmin dmax CHARTS EXTRA     EXTRA = list of extra terms, e.g. 7,8,8l,9
"""
import sys, json
from mpmath import mp, mpf, matrix, log, pi, qr_solve
mp.dps = 50
D, lo, hi, charts, extra = sys.argv[1], mpf(sys.argv[2]), mpf(sys.argv[3]), sys.argv[4], [w for w in sys.argv[5].split(',') if w]
pts = [(mpf(r['d']), mpf(r['P'])) for c in charts for r in json.load(open(f'{D}/{c}.json'))]
pts = sorted(p for p in pts if lo <= p[0] <= hi)
terms = ['4', '5', '6', '6l']+extra
def f(t, d):
    k = t.count('l'); return d**int(t.rstrip('l'))*log(d)**k
c2 = mpf(4)/5*(67-6*pi**2)/18
A = matrix(len(pts), len(terms)); y = matrix(len(pts), 1)
for i, (d, P) in enumerate(pts):
    w = d**-6
    for j, t in enumerate(terms): A[i, j] = w*f(t, d)
    y[i] = w*(P-1-c2*d*d)
x, res = qr_solve(A, y)
print(len(pts), 'spins', mp.nstr(pts[0][0], 4), '..', mp.nstr(pts[-1][0], 4), 'c2 =', mp.nstr(c2, 12), ' rms weighted residual', mp.nstr(res/mp.sqrt(len(pts)), 3))
print('  '+', '.join(f'c{t} = {mp.nstr(x[j], 10)}' for j, t in enumerate(terms)))
