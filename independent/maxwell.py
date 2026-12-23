"""Do the published trial fields solve the raw force-free equations on Kerr?

Nothing here uses the archive's code or the manuscript's reduction.  In coordinates (T,r,t,phi), t=1-cos(theta),
    F = dp ^ (dphi - Om(p) dT) + Sigma H(p)/(Delta s) dr ^ dt ,      s = sin^2(theta) = t(2-t),
and H, Om are fixed by regularity on the future horizon and by the outgoing condition at infinity:
    H = s p_t (r+^2+a^2)(Om-Om_H)/Sigma   (horizon),      H = -Om s p_t   (infinity).
With q = (d log p)-slope at each end this gives Om = Om_H qo/(qo+qi), H = -p Om_H/(qo+qi).
The script forms J^b = nabla_a F^{ab} by exact differentiation of the trial and returns F_ab J^b.
"""
import sys, random, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trial import *

class J1:
    """value and first derivatives in (v,y)"""
    __slots__ = ('c', 'v', 'y')
    def __init__(s, c, v=0, y=0): s.c, s.v, s.y = c, v, y
    def __add__(a, b): b = b if isinstance(b, J1) else J1(b); return J1(a.c+b.c, a.v+b.v, a.y+b.y)
    __radd__ = __add__
    def __neg__(a): return J1(-a.c, -a.v, -a.y)
    def __sub__(a, b): return a+(-b if isinstance(b, J1) else J1(-b))
    def __rsub__(a, b): return (-a)+b
    def __mul__(a, b): b = b if isinstance(b, J1) else J1(b); return J1(a.c*b.c, a.v*b.c+a.c*b.v, a.y*b.c+a.c*b.y)
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = b if isinstance(b, J1) else J1(b); c = a.c/b.c
        return J1(c, (a.v-c*b.v)/b.c, (a.y-c*b.y)/b.c)
    def __rtruediv__(a, b): return J1(b)/a

def forces(field, v, y, i=None):
    b = field.b; d = b.sqrt(); a = 2*d/(1+b); rp = 2/(1+b); OmH = d/2; sX = field.t.s
    # t = y^2 (1 + k U),  U = u(y) + X^2 V;  k = b, or k = 1 when b is absorbed in the coefficients
    k = b if not field.physical else b*0+1
    if field.moebius:                                         # V is polynomial in w = 4v/(1+3v)
        w1 = 1+3*v; U = field.jets(4*v/w1, y, i); W = U['V']; wv = 4/w1**2; wvv = -24/w1**3
        U = dict(U, V={(0, 0): W[0, 0], (0, 1): W[0, 1], (0, 2): W[0, 2], (1, 0): wv*W[1, 0], (1, 1): wv*W[1, 1],
                       (2, 0): wv*wv*W[2, 0]+wvv*W[1, 0]})
    else: U = field.jets(v, y, i)
    X2 = v**(2*sX); X2v = 2*sX*v**(2*sX-1); X2vv = 2*sX*(2*sX-1)*v**(2*sX-2)
    V = U['V']; u = U['u']
    f = u[0]+X2*V[0, 0]; fy = u[1]+X2*V[0, 1]; fyy = u[2]+X2*V[0, 2]
    fv = X2v*V[0, 0]+X2*V[1, 0]; fvy = X2v*V[0, 1]+X2*V[1, 1]
    fvv = X2vv*V[0, 0]+2*X2v*V[1, 0]+X2*V[2, 0]
    def tj(f, fy, fyy): return y*y*(1+k*f), 2*y*(1+k*f)+y*y*k*fy, 2*(1+k*f)+4*y*k*fy+y*y*k*fyy
    t0, ty0, tyy0 = tj(f, fy, fyy)
    tv0, tvv0, tvy0 = y*y*k*fv, y*y*k*fvv, 2*y*k*fv+y*y*k*fvy
    t, tv, ty = J1(t0, tv0, ty0), J1(tv0, tvv0, tvy0), J1(ty0, tvy0, tyy0)
    Y = J1(y, 0, 1); p = Y*Y
    r0 = rp*v**(-sX); r = J1(r0, -sX*r0/v); rv = J1(-sX*r0/v, sX*(sX+1)*r0/v**2)
    # end slopes q = p t_p /s * (1 - beta s), beta = 0 or a^2/(r+^2+a^2)
    def slope(z, beta):
        T0, T1, T2 = tj(*z); T = J1(T0, 0, T1); Tp = J1(T1, 0, T2)/(2*Y); s = T*(2-T)
        return p*Tp/s*(1-beta*s)
    qo, qi = slope(u, 0), slope(U['end'], a*a/(rp*rp+a*a))
    Om = OmH*qo/(qo+qi); H = -p*OmH/(qo+qi)
    dt = lambda g: g.y/ty.c                                   # d/dt at fixed r
    dr = lambda g: (g.v-tv.c/ty.c*g.y)/rv.c                   # d/dr at fixed t
    pt = 2*Y/ty; pr = -tv/ty*(2*Y)/rv
    s = t*(2-t); Sig = r*r+a*a-a*a*s; Del = r*r-2*r+a*a; K = (r*r+a*a)*(r*r+a*a)-a*a*Del*s
    gTT, gTf, gff = -K/(Sig*Del), -2*a*r/(Sig*Del), (Del-a*a*s)/(Sig*Del*s)
    grr, gtt = Del/Sig, s/Sig
    # sqrt(-g) = Sigma in these coordinates
    Prf, PrT = Sig*grr*pr*(gff-Om*gTf), Sig*grr*pr*(gTf-Om*gTT)
    Ptf, PtT = Sig*gtt*pt*(gff-Om*gTf), Sig*gtt*pt*(gTf-Om*gTT)
    Frt = Sig*H/(Del*s); Prt = Sig*grr*gtt*Frt
    Jf, JT = dr(Prf)+dt(Ptf), dr(PrT)+dt(PtT)                 # times sqrt(-g)
    Jr, Jt = -dt(Prt), dr(Prt)
    fT = Om.c*(pr.c*Jr+pt.c*Jt); ff = -(pr.c*Jr+pt.c*Jt)
    fr = pr.c*(Jf-Om.c*JT)+Frt.c*Jt; ft = pt.c*(Jf-Om.c*JT)-Frt.c*Jr
    scale = abs(pt.c)*(abs(dr(Prf))+abs(dt(Ptf))+abs(Om.c)*(abs(dr(PrT))+abs(dt(PtT))))+abs(Frt.c*Jr)
    # residual in the manuscript's normalisation: r_D = (transfield residual) * s R^2 / Sigma
    R = r.c**2+a*a; rD = ft/pt.c*s.c*R*R/Sig.c
    # invariant B^2-E^2 (positive = magnetically dominated)
    inv = (pr*Prf-Om*pr*PrT+pt*Ptf-Om*pt*PtT+Frt*Prt).c/Sig.c
    return dict(fT=fT, fphi=ff, fr=fr, ft=ft, scale=scale, rD=rD, inv=inv, Om=Om.c/OmH, H=H.c, r=r.c, t=t.c, a=a, p=p.c)

MID = {'6': lambda z: (5+2*z)/(55-18*z), '3': lambda z: 71*(20+7*z)/(200*(20-7*z)+71*(20+7*z)),
       '4': lambda z: (4+z)/8, '5': lambda z: 89*(5+z)/(625+53*z),
       '10': lambda z: 21*(16+3*z)/(400+51*z), '14': lambda z: 11*(5+z)/(60+10*z)}
ORDER = ['T', 'I', 'H', 'G', 'F', 'E', 'D', 'C', 'B', 'A', '6', '3', '4', '5', '10', '14']
def edges(ch, J):
    dy = [Fr(0)]+[Fr(1, 2**k) for k in range(30, 0, -1)]
    if ch == '5': return dy+[Fr(13, 16), Fr(1)]
    if ch in ('10', '14'): return dy+[Fr(11, 16), Fr(7, 8), Fr(1)]
    return [Fr(0)]+[Fr(1, 2**(J-1-i)) for i in range(J)]
def open_chart(root, ch):
    folder = f'{root}/stage{ch}/data' if ch in MID else f'{root}/stage{8 if ch in "AB" else 9}/data/{ch}'
    T = Trial(folder); T.edges = edges(ch, len(T.deg)); assert len(T.edges) == len(T.deg)+1
    return T
class Scaled(Field):
    """terminal chart: one stored shape at d_T, all coefficients multiplied by (d/d_T)^2"""
    def __init__(self, T, factor, b): Field.__init__(self, T, factor*0, b); self.f = factor
    def jets(self, v, y, i=None):
        U = Field.jets(self, v, y, i); g = self.f
        return dict(u=[g*x for x in U['u']], V={k: g*x for k, x in U['V'].items()}, end=[g*x for x in U['end']])
def field_at(T, ch, z):
    """trial at spin coordinate z in [-1,1] (for chart T, z in (0,1] is d/d_T)"""
    if ch in MID: b = q(MID[ch](z)); f = Field(T, q(z), b); f.physical = f.moebius = False; return f
    c, s = Fr(T.meta['center']), Fr(T.meta['scale'])
    d = c*z if ch == 'T' else c*(1+s*z)/(1-s*z); b = q(d*d)
    f = Scaled(T, q(z*z), b) if ch == 'T' else Field(T, q(z), b)
    f.physical, f.moebius = True, ch not in 'AB'; return f

if __name__ == '__main__':
    root, ch, seed, npan, npt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ctx.prec = 512; T = open_chart(root, ch)
    # ball radii in the three-term recurrence grow like (1+sqrt 2)^k, so carry 1.3 bits per radial degree
    ctx.prec = int(os.environ.get('PREC', 0)) or int(1.3*T.m)+400
    rng = random.Random(f'{seed}-{ch}')
    z = Fr(rng.randrange(1, 1001), 1000) if ch == 'T' else Fr(rng.randrange(-1000, 1001), 1000)
    fld = field_at(T, ch, z); b = fld.b
    pans = sorted(set([len(T.deg)-1]+[rng.randrange(0, len(T.deg)) for _ in range(npan-1)]))
    up = lambda z: float(abs(z).upper()); rows = []
    for i in pans:
        for _ in range(npt):
            y = T.edges[i]+(T.edges[i+1]-T.edges[i])*Fr(rng.randrange(1, 1000), 1000)
            v = Fr(rng.randrange(1, 1000), 1000)
            o = forces(fld, q(v), q(y), i)
            rows.append(dict(panel=i, y=float(y), r=float(o['r']), rel=max(up(o[k]/o['scale']) for k in ('fr', 'ft')),
                             tor=max(up(o[k]) for k in ('fT', 'fphi')), rD=up(o['rD']/q(y)**(arb(1)/4)),
                             dom=bool(o['inv'] > 0), Om=float(o['Om']), ok=bool(o['Om'] > 0 and o['Om'] < 1 and o['H'] < 0)))
    print(json.dumps(dict(chart=ch, seed=seed, spin_coordinate=str(z), b=float(b), a_over_M=float(2*b.sqrt()/(1+b)), points=len(rows),
          max_relative_force=max(r['rel'] for r in rows), max_toroidal_force=max(r['tor'] for r in rows), max_rD=max(r['rD'] for r in rows),
          magnetically_dominated=all(r['dom'] for r in rows), outward_energy_flux=all(r['ok'] for r in rows),
          omega_ratio=[min(r['Om'] for r in rows), max(r['Om'] for r in rows)])))
