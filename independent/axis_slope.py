"""Rotation next to the axis: the expansion of the text against direct evaluation of the approximate solutions.

Section "Polar rotation and the appearance of a minimum" derives, for the exact solution with p = y^2 -> 0,

    Omega/Omega_H - 1/2 = kappa p + K p^(3/2) + O(p^(2-eps)),
    8 kappa = f_o - (e+1/e-1) f_i + f''(0),      K = sqrt(2) a (Omega_H/2)^2 f_o^(3/2),

where f is the axial limit of F, f_i its value at the horizon, f_o its value at infinity and f'' the second
derivative in zeta at the horizon.  kappa is a combination of data along the axis; the left side is the ratio of the
two loads.  The formula therefore uses the field equation, and the p^(3/2) term comes from the outer light surface.
For an accurate approximate solution both sides must agree up to a remainder of order p^2 log p.

usage: axis_slope.py ROOT CHART [z ...]     z = spin coordinates in [-1,1] (chart T: in (0,1]); exit status 1 on failure
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from maxwell import *

def loads(fld, y):
    """q_o and q_i at y, from w = F + (p dF/dp) and q = w (1/(F(2-pF)) - p beta)"""
    b, k, p, out = fld.b, (arb(1) if fld.physical else fld.b), y*y, []
    J = fld.jets(arb(1), y)
    for (f, fy), beta in ((J['u'][:2], arb(0)), (J['end'][:2], b/(1+b))):
        F = 1+k*f; w = F+y*k*fy/2; out.append(w*(1/(F*(2-p*F))-beta*p))
    return out

def axis(fld):
    b, k, s = fld.b, (arb(1) if fld.physical else fld.b), fld.t.s
    J = fld.jets(arb(1), arb(0)); e = (1-b)/(1+b); a = 2*b.sqrt()/(1+b)
    fi, fo = 1+k*J['end'][0], 1+k*J['u'][0]
    # f = f_o + k X^2 V, X = v^s, and dX/dzeta = 0, d2X/dzeta2 = -e/(1+e) at the horizon
    # on the slow charts V is stored as a polynomial in 4v/(1+3v), whose derivative at v = 1 is 1/4
    f2 = -k*e/(1+e)*(2*J['V'][0, 0]+J['V'][1, 0]*(arb(1)/4 if fld.moebius else 1)/s)
    return (fo-(e+1/e-1)*fi+f2)/8, arb(2).sqrt()*a*(b/16)*fo**(arb(3)/2), a

if __name__ == '__main__':
    root, ch = sys.argv[1], sys.argv[2]; zs = [Fr(z) for z in sys.argv[3:]] or [Fr(1, 4) if ch == 'T' else Fr(-9, 10), Fr(1, 2), Fr(1)]
    ctx.prec = 512; T = open_chart(root, ch); ctx.prec = int(1.3*T.m)+400; out, bad = [], 0
    for z in zs:
        fld = field_at(T, ch, z); kappa, K, a = axis(fld); rem = []
        for n in range(5, 13):
            y = q(Fr(1, 2**n)); p = y*y; qo, qi = loads(fld, y); L = (qo-qi)/(2*(qo+qi))
            rem.append(float((L-kappa*p-K*p*y)/(a*p)**2))
        # In units of (a p)^2 the remainder must stay bounded and settle.  An error in kappa would make it grow
        # fourfold, and an error in K twofold, from each y to the next.  Below a = 1e-5 the p^(3/2) term, of order a^3,
        # is smaller than the accuracy of the stored solutions, so that there only kappa is tested.
        p, y, a2 = float(p), float(y), float(a)**2; step = [abs(s-r) for r, s in zip(rem, rem[1:])]
        error = dict(kappa=abs(rem[-1])*a2*p/max(abs(float(kappa)), 1e-3*a2)); good = max(map(abs, rem)) < 15 and error['kappa'] < 1e-5
        if a > 1e-5:
            error['K'] = step[-1]*a2*y/float(K); good = good and all(s < .8*r for r, s in zip(step, step[1:])) and error['K'] < 1e-4
        bad += not good
        out.append(dict(a=float(a), kappa=float(kappa), K=float(K), kappa_over_a2=float(kappa/a**2), remainder=[float('%.4g' % r) for r in rem],
                        relative_error_below={k: float('%.1e' % x) for k, x in error.items()}, ok=good))
    print(json.dumps(dict(chart=ch, points=out))); sys.exit(bool(bad))
