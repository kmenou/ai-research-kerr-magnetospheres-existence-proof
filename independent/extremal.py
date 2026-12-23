"""The formulas behind the section "Extremal spin in Lean", derived from the field (2) of the paper by symbolic algebra.

M=1, t=1-cos(theta), s=t(2-t), Sigma=r^2+a^2(1-t)^2, Delta=r^2-2r+a^2, R=r^2+a^2.  Subscripts are partial derivatives.
In ingoing coordinates the coefficient of dr^dt is B/Delta.  Checked here:
  1. B = p_t (a-R Om) + Sigma H/s
  2. H'(0) = -2 (Om_H-Om(0)) from B=0 at the pole of the horizon, and the value of B/Delta on the axis for every 0<a<=1
  3. its limit at the horizon for a<1, and its pole for a=1
  4. for a=1, B_r=0 on the horizon as an equation for the position of the magnetic surfaces, d_r t at fixed p
  5. the logarithm in d_r t at the pole
The script does not use the Lean project.  The statements themselves are proved there (extremal_axis, subextreme_axis, corner_precise).
"""
from sympy import *
r, t, a, Q = symbols('r t a Q', positive=True); w0, w1, h1, h2, q2 = symbols('w0 w1 h1 h2 q2')
Om, H = Function('Om'), Function('H')
s = t*(2-t); Sig = r**2+a**2*(1-t)**2; Del = r**2-2*r+a**2; R = r**2+a**2
rp, rm = 1+sqrt(1-a**2), 1-sqrt(1-a**2); OmH = a/(2*rp)
zero = lambda e: simplify(e) == 0

# --- 1. dT = dv-(R/Delta)dr and dphi = dphi_in-(a/Delta)dr in dp^(dphi-Om dT) + Sigma H/(Delta s) dr^dt
p = Function('p')(r, t); wedge = lambda A, C, i, j: A[i]*C[j]-A[j]*C[i]
dp, eta = (0, diff(p, r), diff(p, t), 0), (-Om(p), (Om(p)*R-a)/Del, 0, 1)         # components along dv, dr, dt, dphi_in
assert zero(Del*wedge(dp, eta, 1, 2)+Sig*H(p)/s-(diff(p, t)*(a-R*Om(p))+Sig*H(p)/s))
print('1. coefficient of dr^dt')

# --- 2. on the axis, with p = Q t + q2 t^2, Om = w0 + w1 p, H = h1 p + h2 p^2
P = Q*t+q2*t**2
axis = limit(diff(P, t)*(a-R*(w0+w1*P))+Sig*(h1*P+h2*P**2)/s, t, 0)
slope = solve(simplify(axis.subs(r, rp)), h1)[0]; assert zero(slope+2*(OmH-w0))
val = simplify(axis.subs(h1, slope)/Del); assert zero(val+OmH*(r+rp)/(r-rm)*Q)
print("2. H'(0) = -2(Om_H-Om(0)), axis value = -Om_H (r+r_+)/(r-r_-) p_t")

# --- 3. the horizon
assert zero(limit(val, r, rp)+a*Q/(2*sqrt(1-a**2)))
assert zero(val.subs(a, 1)+(r+1)*Q/(2*(r-1))) and limit((r-1)*val.subs(a, 1), r, 1) == -Q
last = sqrt(1155)/34; factor_last = simplify(last/(2*sqrt(1-last**2))); assert factor_last == sqrt(1155)/2
print('3. limit -a p_t/(2 sqrt(1-a^2)) for a<1, simple pole for a=1; factor at a = sqrt(1155)/34:', N(factor_last, 6))

# --- 4. a=1.  On the horizon p = p0(t), p_r = f(t), Om = om(t).  B=0 gives H, and derivatives in p are derivatives in t over p0'
p0, f, om = (Function(n)(t) for n in ('p0', 'f', 'om')); S = 1+(1-t)**2
H0 = -(s/S)*(1-2*om)*diff(p0, t); d = lambda g: diff(g, t)/diff(p0, t)
B_r = diff(f, t)*(1-2*om)+diff(p0, t)*(-2*om-2*d(om)*f)+(2*H0+S*d(H0)*f)/s     # R=2, R_r=2, Sigma=S, Sigma_r=2 at r=1
move = -f/diff(p0, t)                                                          # d_r t at fixed p
law = diff(S/s*move, t)+(2/s)*(1+S*om/(1-2*om))
assert zero(law+(S/s)/((1-2*om)*diff(p0, t))*B_r)
print('4. B_r = 0 is d/dt[(Sigma/s) d_r t|_p] = -(2/s)(1+Sigma Om/(1-2 Om))')

# --- 5. both conditions at the ends give Om(0) = Om_H/2 = 1/4 if p_t > 0 on the axis there
right = -(2/s)*(1+S*Rational(1, 4)/(1-Rational(1, 2)))
assert limit(t*right, t, 0) == -2 and limit(t*diff(S/s*(-2*t*log(t)), t), t, 0) == -2
print('5. d_r t|_p contains -2 t log t')
print('all identities hold')
