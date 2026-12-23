"""Entrywise comparison of the archive's C++ quadratic form with the independent derivation, at random points of one chart."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quadform import *
from specs import SPEC, panel_y
root, tables, exe, chart, seed, nspin, npt = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
sp = SPEC[chart]; ctx.prec = 512; T = open_chart(root, chart); ctx.prec = int(1.3*T.m)+400
rng = random.Random(f'{seed}-{chart}'); worst = 0; low = 9; cnt = 0; bad = []; n = sp['pan']
near = (lambda x, e: x > .8*e) if chart == '14' else None
expo = int(open(tables+'0.tbl').read(64).split()[2])                              # x = a8^expo, exponent stated in the table header
for _ in range(nspin):
    z = Fr(rng.randrange(-1024, 1025), 1024); fld = field_at(T, chart, z); pts = []
    for _ in range(npt):
        panel = rng.choice([0, 1, 5, 10, n-4, n-3, n-2, n-1, n-1]); Y = Fr(rng.randrange(-1023, 1024), 1024); y = panel_y(chart, panel, Y)
        a8 = Fr(rng.randrange(80, 1023), 1024)                                       # table radial variable, x = a8^expo
        tau = Fr(3, 64)+(sp['tmax']-Fr(3, 64))*Fr(rng.randrange(0, 65), 64); j = rng.choice(list(sp['rows']))
        pts.append((panel, Y, y, a8, tau, j))
    text = '\n'.join(f'{float(z)!r} {float(a8)!r} {float(Y)!r} {float(tau*tau)!r} {panel} {float(j)!r}' for panel, Y, y, a8, tau, j in pts)
    res = subprocess.run([exe, tables, sp['floor'], sp['diag'], sp['extra'], '8' if chart == 'A' else chart, 'x'], input=text+'\n', capture_output=True, text=True).stdout.splitlines()
    assert len(res) == len(pts), 'checker driver stopped early'
    for (panel, Y, y, a8, tau, j), line in zip(pts, res):
        if line.startswith('fail'): bad.append((panel, float(a8), line)); continue
        w = list(map(float, line.split())); code = [[(w[3*(5*i+k)], w[3*(5*i+k)+1], w[3*(5*i+k)+2]) for k in range(5)] for i in range(5)]
        xi = -expo*q(a8).log()
        M, info = Qplus(fld, xi, q(tau), q(y), q(j), sp['rows'][j], sp['floor'], sp['diag'], sp['extra'], sp.get('comparison', {}).get(j), near)
        dev = 0
        for i in range(5):
            for k in range(i, 5):
                re, im = float(M[i][k].real), float(M[i][k].imag)/float(tau); cr, ci, rad = code[i][k]
                if (i, k) == (3, 4): im = ci                                         # deleted by the real-slope argument
                size = max(1e-3, abs(re), abs(im)); dev = max(dev, max(abs(re-cr), abs(im-ci))/size)
        worst = max(worst, dev); cnt += 1; low = min(low, min(pivots(M)))
        if dev > 1e-4: bad.append((panel, float(Y), float(a8), float(tau), float(j), dev))
print(json.dumps(dict(chart=chart, seed=seed, points=cnt, worst_relative_entry_difference=worst, smallest_pivot=low, flagged=len(bad), examples=bad[:6])))
