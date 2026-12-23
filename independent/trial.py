"""Independent reader and evaluator for the polynomial trial fields.

Written from the prose description of the data format (manuscript, "The reference
and its polynomial residual"), not from the archive's own reader.  Arithmetic is
python-flint ball arithmetic at the precision set by the caller.

    F(v,y) = 1 + b*( u(y) + X^2 V(v,y) ),   X = v^s = r_+/r,   p = y^2,   1-cos(theta) = p F
"""
import json, zlib, hashlib
from pathlib import Path
from fractions import Fraction as Fr
from flint import arb, acb, fmpq, fmpz, arb_mat, acb_mat, ctx

def q(x):
    """exact rational -> ball"""
    x = Fr(x)
    return arb(fmpq(x.numerator, x.denominator))

def cheb(x, n):
    """T_k, T_k', T_k'' at x for k=0..n (three-term recurrences)."""
    T, D, E = [x*0+1, x], [x*0, x*0+1], [x*0, x*0]
    for k in range(2, n+1):
        T.append(2*x*T[-1]-T[-2])
        D.append(2*x*D[-1]+2*T[k-1]-D[-2])
        E.append(2*x*E[-1]+4*D[k-1]-E[-2])
    return T[:n+1], D[:n+1], E[:n+1]

class Trial:
    def __init__(self, folder, check_hash=True):
        folder = Path(folder)
        self.meta = h = json.loads((folder/'reference.json').read_text())
        self.path = folder/'reference.dat'
        if check_hash:
            assert hashlib.sha256(self.path.read_bytes()).hexdigest() == h['sha256'], 'data digest'
        self.m, self.deg, self.nspin, self.bits = h['m'], h['deg'], h['n'], h['bits']
        self.s = h.get('s', 8)
        J = len(self.deg)
        self.edges = [Fr(0)]+[Fr(1, 2**(J-1-i)) for i in range(J)]
        self.width = self.bits//8+2
    def panel(self, y):
        """index of the angular panel containing the real number y in (0,1]"""
        y = float(y); i = 0
        while float(self.edges[i+1]) < y: i += 1
        return i
    def _raw(self, i):
        lo, hi, pos, size = self.meta['chunks'][i]
        with open(self.path, 'rb') as f:
            f.seek(pos); buf = zlib.decompress(f.read(size))
        return lo, hi, buf
    def rows(self, i, spin):
        """global rows first contributed by panel i, summed over spin degree at T_k(spin)."""
        import numpy as np
        lo, hi, buf = self._raw(i)
        n, R, C, w = self.nspin, hi-lo, self.m, self.width
        A = np.frombuffer(buf, np.uint8).reshape(w, n*R*C).T        # little-endian bytes of each entry
        raw = A.tobytes()
        T = cheb(spin, n-1)[0]
        out = []
        for r in range(R):
            row = []
            for c in range(C):
                acc = spin*0
                for k in range(n):
                    j = ((k*R+r)*C+c)*w
                    u = int.from_bytes(raw[j:j+w], 'little')
                    z = u//2 if u % 2 == 0 else -(u+1)//2
                    acc += T[k]*z
                row.append(acc*q(Fr(1, 2**self.bits)))
            out.append(row)
        return out
    def slope_scale(self, i):
        """derivative multiplier attached to the right end of panel i (nearest double, used exactly)"""
        return Fr(float((self.edges[i+1]-self.edges[i])/self.deg[i]**2))
    def coefficients(self, i, spin):
        """Chebyshev coefficients (angular degree j, radial column c) on panel i at the given spin coordinate."""
        J, n = len(self.deg), self.deg[i]
        zero = [spin*0]*self.m
        own = self.rows(i, spin)
        if i == 0: left_val, left_der, own = own[0], zero, own[1:]
        else:
            prev = self.rows(i-1, spin); left_val, left_der = prev[-2], prev[-1]
        if i == J-1: right_val, right_der, inner = zero, own[-1], own[:-1]
        else: right_val, right_der, inner = own[-2], own[-1], own[:-2]
        assert len(inner) == n-3
        omit = [2*n//3, 2*n//3+1, n-1, n]
        keep = [j for j in range(n+1) if j not in omit]
        H = self.edges[i+1]-self.edges[i]
        el = self.slope_scale(i-1) if i else self.slope_scale(0)
        er = self.slope_scale(i)
        # value and d/dY of T_j at Y=-1,+1;  d/dy = (2/H) d/dY
        e = [[Fr((-1)**j) for j in range(n+1)], [Fr((-1)**(j+1)*j*j)*2*el/H for j in range(n+1)],
             [Fr(1)]*(n+1), [Fr(j*j)*2*er/H for j in range(n+1)]]
        M = arb_mat(4, 4, [q(e[a][k]) for a in range(4) for k in omit])
        Minv = M.inv()
        rhs = [left_val, left_der, right_val, right_der]
        co = [None]*(n+1)
        for j, row in zip(keep, inner): co[j] = row
        res = []
        for a in range(4):
            res.append([rhs[a][c]-sum((inner[k][c]*q(e[a][j]) for k, j in enumerate(keep)), spin*0) for c in range(self.m)])
        for t, k in enumerate(omit):
            co[k] = [sum((Minv[t, a]*res[a][c] for a in range(4)), spin*0) for c in range(self.m)]
        return co
class Field:
    """trial at one spin coordinate; panels are assembled on demand"""
    def __init__(self, trial, spin, b):
        self.t, self.spin, self.b, self.cache = trial, spin, b, {}
    def jets(self, v, y, i=None):
        """Taylor data at (v,y): u,u_y,u_yy and V, V_v, V_y, V_vv, V_vy, V_yy, plus end sums V(1,y) etc."""
        T = self.t
        if i is None: i = T.panel(y.real if isinstance(y, acb) else y)
        if i not in self.cache: self.cache[i] = T.coefficients(i, self.spin)
        co = self.cache[i]; n = T.deg[i]
        l, r = q(T.edges[i]), q(T.edges[i+1]); k = 2/(r-l)
        A = cheb((2*y-l-r)/(r-l), n); A = [A[0], [k*z for z in A[1]], [k*k*z for z in A[2]]]
        R = cheb(2*v-1, T.m-2); R = [R[0], [2*z for z in R[1]], [4*z for z in R[2]]]
        col = [[sum((A[d][j]*co[j][c] for j in range(n+1)), v*0) for c in range(T.m)] for d in range(3)]
        u = [col[d][0] for d in range(3)]
        def V(dv, dy): return sum((R[dv][c-1]*col[dy][c] for c in range(1, T.m)), v*0)
        end = [u[d]+sum((col[d][c] for c in range(1, T.m)), v*0) for d in range(3)]   # v=1, X=1
        return dict(u=u, V={(a, c): V(a, c) for a in range(3) for c in range(3) if a+c <= 2}, end=end)
