"""Constants of the small-spin expansion from the trial fields, with the closed-form terms imposed, against the literature."""
import sys, json
from mpmath import mp, mpf, matrix, log, pi, zeta, qr_solve, sqrt, taylor, nstr
mp.dps = 60; D = sys.argv[1]
c2 = mpf(4)/5*(67-6*pi**2)/18; l6 = (9-pi**2)/875
# closed form of the alpha^6 power coefficient (Camilloni et al. 2022, eq. 6.7) -> coefficient of x^4, x = alpha/(1+sqrt(1-alpha^2))
E6 = pi*(54684*pi**4+421995*pi**2-8912812-12636*zeta(3))/9525600
# E = (2 pi/3) x^2 (1 + c2 x^2 + c4 x^4), x^2 = u: alpha^2/4 (1 + alpha^2/2 + 5 alpha^4/16 + ...)
A = mpf(1)/4; x2 = [A, A/2, A*5/16]                       # coefficients of alpha^2, alpha^4, alpha^6 in x^2
c4 = (E6/(2*pi/3)-x2[2]-c2*2*x2[0]*x2[1])/x2[0]**3
pts = sorted((mpf(r['d']), mpf(r['P'])) for c in 'DCBA' for r in json.load(open(f'{D}/{c}.json')))
def fit(lo, hi, terms, fixed):
    P = [p for p in pts if lo <= p[0] <= hi]; M = matrix(len(P), len(terms)); y = matrix(len(P), 1)
    g = lambda t, d: d**int(t.rstrip('l'))*log(d)**t.count('l')
    for i, (d, v) in enumerate(P):
        for j, t in enumerate(terms): M[i, j] = g(t, d)/d**6
        y[i] = (v-1-sum(c*g(t, d) for t, c in fixed.items()))/d**6
    x, res = qr_solve(M, y); return dict(zip(terms, x)), res/sqrt(len(P))
print('c4 from the closed form:', nstr(c4, 14))
a, r = fit(1e-5, .016, ['4', '5', '6', '6l', '7', '7l', '8', '8l', '9', '9l'], {'2': c2}); print('c4 fitted:', nstr(a['4'], 14), ' difference', nstr(a['4']-c4, 3))
for lo, hi in ((1e-5, .016), (1e-4, .016), (1e-3, .03)):
    a, r = fit(lo, hi, ['5', '6', '7', '7l', '8', '8l', '9', '9l'], {'2': c2, '4': c4, '6l': l6}); print(f'range {lo}..{hi}: c5 = {nstr(a["5"], 13)}, c6 = {nstr(a["6"], 11)}, c7 = {nstr(a["7"], 8)}, c7l = {nstr(a["7l"], 8)}   residual {nstr(r, 2)}')
b, r = fit(1e-4, .016, ['5', '6', '6l', '7', '7l', '8', '8l', '9', '9l'], {'2': c2, '4': c4}); print('log coefficient free:', nstr(b['6l'], 12), ' exact (9-pi^2)/875 =', nstr(l6, 12), ' published -0.0027081(2)')
pub = lambda d: 1+mpf('.34588327')*d**2-mpf('.70309718')*d**4+mpf('.0483269')*d**5+(mpf('.1837383')-mpf('.0027081')*log(d))*d**6
