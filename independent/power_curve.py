"""Normalised power P = 12 P_N/(pi b) of the trial fields at high precision, from my own reader of the data.

Omega = Omega_H qo/(qo+qi), I = -2 pi p Omega_H/(qo+qi)  =>  P(d) = 12 int_0^1 y^3 qo/(qo+qi)^2 dy.
Only two linear functionals of the radial rows are needed (the outer value and the value at the horizon), so the
data are contracted once, exactly, and many spins are then cheap.
usage: power_curve.py ROOT CHART NSPIN      NSPIN Chebyshev-like spin coordinates; writes d, b, P
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from maxwell import *
import numpy as np
class Ends(Trial):
    """same assembly as Trial, but with the two columns (value at infinity, value at the horizon)"""
    def __init__(s, T):
        s.__dict__.update(T.__dict__); s.full = T.m; s.m = 2; s.store = {}
    def exact(s, i):
        if i not in s.store:
            lo, hi, buf = s._raw(i); n, R, C, w = s.nspin, hi-lo, s.full, s.width
            A = np.frombuffer(buf, np.uint8).reshape(w, n*R, C).astype(np.int64); low = A[0] & 1; sg = 1-2*low
            first = [sum(int(A[j, r, 0]) << (8*j) for j in range(w)) for r in range(n*R)]
            first = [u//2 if u % 2 == 0 else -(u+1)//2 for u in first]
            tot = np.einsum('jrc,rc->jr', A, sg); one = (sg*low).sum(axis=1)
            total = [(sum(int(tot[j, r]) << (8*j) for j in range(w))+int(one[r]))//2 for r in range(n*R)]
            s.store[i] = (n, R, first, total)
        return s.store[i]
    def rows(s, i, spin):
        n, R, first, total = s.exact(i); Tk = cheb(spin, n-1)[0] if n > 1 else [spin*0+1]; sc = q(Fr(1, 2**s.bits))
        return [[sc*sum((Tk[k]*arb(fmpz(arr[k*R+r])) for k in range(n)), arb(0)) for arr in (first, total)] for r in range(R)]
def legendre(n): return [arb.legendre_p_root(n, k, weight=True) for k in range(n)]
def power(T, ch, z, nod, value=None):
    fld = field_at(T, ch, z); b = fld.b; k = arb(1) if fld.physical else b; g = getattr(fld, 'f', arb(1)); beta = b/(1+b); tot = arb(0)
    for i in range(len(T.deg)):
        co = T.coefficients(i, fld.spin); N = T.deg[i]; l, r = q(T.edges[i]), q(T.edges[i+1]); kk = 2/(r-l)
        for x, w in nod:
            A = cheb(x, N); y = (l+r)/2+(r-l)/2*x
            def slope(c, be):
                f = g*sum((co[j][c]*A[0][j] for j in range(N+1)), arb(0)); fy = g*kk*sum((co[j][c]*A[1][j] for j in range(N+1)), arb(0))
                F = 1+k*f; p = y*y; w_ = F+y*k*fy/2; S = F*(2-p*F); return w_*(1/S-be*p)
            qo, qi = slope(0, arb(0)), slope(1, beta); tot += w*(r-l)/2*12*y**3*qo/(qo+qi)**2
    return b, tot
if __name__ == '__main__':
    root, ch, ns = sys.argv[1], sys.argv[2], int(sys.argv[3]); ctx.prec = 512; T0 = open_chart(root, ch); ctx.prec = 700
    T = Ends(T0); nod = legendre(34); out = []
    zs = [Fr(round(1000*float((arb.pi()*q(Fr(2*k+1, 2*ns))).cos())), 1000) for k in range(ns)] if ch != 'T' else [Fr(k+1, ns) for k in range(ns)]
    for z in zs:
        b, P = power(T, ch, z, nod); out.append(dict(chart=ch, z=str(z), d=b.sqrt().str(50, radius=False), P=P.str(50, radius=False), rad=float(P.rad())))
    print(json.dumps(out))
