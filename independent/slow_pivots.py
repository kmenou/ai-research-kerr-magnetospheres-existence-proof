"""Independent evaluation of the central inequality on the slow-spin charts B..I and T, where the archive uses one
universal box check instead of tables.  Uses only my own quadratic form (quadform.py) and trial reader."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from quadform import *
from specs import SPEC
root, chart, seed, nspin, npt = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
sp = SPEC['A']; ctx.prec = 512; T = open_chart(root, chart); ctx.prec = int(1.3*T.m)+400
rng = random.Random(f'{seed}-{chart}'); low = 9; cnt = 0; where = None
class Mob:
    """present the field in v although V is stored as a polynomial in 4v/(1+3v)"""
    def __init__(s, f): s.f, s.b, s.t, s.physical = f, f.b, f.t, f.physical
    def jets(s, v, y, i=None):
        if not s.f.moebius: return s.f.jets(v, y, i)
        w1 = 1+3*v; U = s.f.jets(4*v/w1, y, i); W = U['V']; wv = 4/w1**2
        return dict(U, V={(0, 0): W[0, 0], (0, 1): W[0, 1], (1, 0): wv*W[1, 0], (1, 1): wv*W[1, 1]})
for _ in range(nspin):
    z = Fr(rng.randrange(1, 1025), 1024) if chart == 'T' else Fr(rng.randrange(-1024, 1025), 1024)
    fld = Mob(field_at(T, chart, z))
    for _ in range(npt):
        y = Fr(rng.randrange(1, 1024), 1024)*Fr(1, 2**rng.choice([0, 0, 0, 1, 2, 5, 9])); a8 = Fr(rng.randrange(80, 1023), 1024)
        tau = Fr(3, 64)+(sp['tmax']-Fr(3, 64))*Fr(rng.randrange(0, 65), 64); j = rng.choice(list(sp['rows']))
        M, info = Qplus(fld, -8*q(a8).log(), q(tau), q(y), q(j), sp['rows'][j], sp['floor'], sp['diag'], sp['extra'], sp['comparison'][j], None)
        m = min(pivots(M)); cnt += 1
        if m < low: low = m; where = (float(z), float(y), float(a8), float(tau), float(j))
print(json.dumps(dict(chart=chart, seed=seed, points=cnt, smallest_pivot=low, at=where)))
