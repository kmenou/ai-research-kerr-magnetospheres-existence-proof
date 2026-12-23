"""Exact local algebra tests for Polar magnetospheres at every Kerr spin.

Python 3 + SymPy. No certificate or numerical input. These identities check signs
and cancellations. They cannot verify analytic bounds or existence arguments.
"""
import sympy as s

if not __debug__:
    raise RuntimeError("Run without -O")

def verify(expr, what):
    remainder = s.cancel(s.together(expr))
    if remainder != 0:
        raise ValueError(what, remainder)
    print("ok", what)

t,p,q,a,O,beta,A2,L,m,C,B = s.symbols("t p q a O beta A2 L m C B")
S=t*(2-t)/p
h=1-beta*p*S
G=S/h**2
c=1-a*O*p*S
K=A2*c**2/S-p*L**2*m**2
Rcal=1+p*G*C**2
T=(K*Rcal/q-p*L**2*q)/2
star=T-A2/S*(2-2*q*(1-t)/h)
N=(2*q-1)**2/(2*q)
B1=q*(2*beta-2/(2-t))/h-a*O/q+p*S*a**2*O**2/(2*q)
target=A2*(N/S+p*B1)-p*L**2/2*(m**2/q+q)+p*K*G*C**2/(2*q)
verify(star-target, 'null Lagrangian')
pr=s.diff(star,q)
verify(pr + K*Rcal/(2*q**2)+p*L**2/2-2*A2*(1-t)/(S*h), 'pressure and invariant')
verify(s.diff(pr,q)-K*Rcal/q**3, 'slope derivative')
verify(s.diff(star,C)-p*K*G*C/q, 'radial flux')
R,delta=s.symbols("R delta")
DD=delta*c**2-S*p*R**2*L**2*m**2
prad=-p*C/q
pt=h/(S*q)
Td= (DD*(prad**2+p*S*pt**2)/(R*h)-R*h*p**2*L**2)/(2*delta*p*S)
verify(Td*delta*S*q/(R*h)-T.subs(A2,delta/R**2), 'direct action and Jacobian')
verify(R*L*m*pt-R*h*L/S - R*h*L*(m-q)/(S*q), 'ingoing component')

# Formal scaling without evaluating any logarithmic coefficients.
w,u,z,d,k,D1,D2,n,n2,I2,Bc,Qo=s.symbols('w u e2 d k D1 D2 n n2 I2 Bc Qo')
H=s.Rational(1,2)
def trunc2(expr):
    return s.series(expr,w,0,3).removeO().expand()

a2=1-z*w*w
R=(1+u*w)**2+a2
alpha=(u*u-z)/(R*R)
qt=H+w*n+w**2*n2
qo=H+w*w*Qo
J=qo+H+d*w+w**2*I2
m=trunc2(2*J/R-qo)
beta=a2/R
# S=4 exp(2(D-log y)-2 beta) + O(w^2), exact n=0 pressure
Sinv=trunc2((1-w*(2*D1+u)+w*w*D2)/(4*k*k))
Nq=trunc2(2-1/(2*qt**2))
L2=trunc2(a2/(4*J**2))
load=trunc2(L2*(trunc2((m/qt)**2)-1)/2)
pressure=trunc2(trunc2(alpha)*Sinv*Nq/p+(u*u-z)*w*w*(1-Bc)/4+load)
m1=d-u
T2=(u*u-z)/4*(1-Bc+(-24*n*n-8*n*(3*u+2*D1))/(4*k*k*p))+(-u*d+(u*u+z)/2)/2+(m1**2-4*m1*n+3*n**2)/2-d*(m1-n)
form=(w*n+w*w*n2)*(u*u-d*d)/(2*k*k*p)+(d-u)*w/2+w*w*(I2/2+T2)
verify((pressure-form).subs(z,d*d-k*k*p), 'first two homogeneous pressure orders')
nx=k*k*p/(u+d)
verify(form.expand().coeff(w,1).subs(n,nx), 'first light-surface removal')
n2x=(-k*k*p*(I2+2*T2)/(u**2-d**2)).subs({n:nx,z:d*d-k*k*p})
verify((n2x-(I2-u*d+(u*u+z)/2)-
      (u*u-z)*n2x/(k*k*p)-(u*u-z)/2*(1-Bc+(-24*nx*nx-8*nx*(3*u+2*D1))/(4*k*k*p))
      -(m1-nx)*(m1-3*nx-2*d)).subs(z,d*d-k*k*p),'second factorization')
verify((n2x-I2+u*d-u*u).subs(p,(d*d-u*u)/k**2), 'second horizon trace')
# e=0, radial derivative, including formal variation of D1 and Bc
r0=n2x.subs(p,d*d/k**2)
verify(r0.subs(u,0)-I2,'second extremal trace')
verify(s.diff(r0,u).subs(u,0)+d,'second extremal radial derivative')
verify(s.diff(r0,Bc).subs(u,0)+s.diff(r0,D1).subs(u,0), 'integral data absent at first radial order')
verify(-nx/(2*k*k)-(u*u-d*d)*p/(4*d*(u+d)**2)+p/(4*d), 'singular spin derivative subtraction')
print('All algebra tests passed.')

