"""Algebra behind the radius bounds, magnetic comparison and example enclosures."""
from fractions import Fraction as F
import sympy as sy
import series as sr
from flint import fmpq as Q,arb
z,t,o,b=sy.symbols('z t o b')
s=t*(2-t);h=(1+b)/2
rho=1+b*z**2; c=1-b*s*o/h
B=h*z**2-rho*o
L=z*z*(1-z)*(1-b*z)
sig=1+b*z*z*(1-s)
n=h**2*L*c**2-b*s*B**2
def check(x):assert sy.cancel(x)==0
check(sy.diff(n,t)+b*sy.diff(s,t)*(2*h*L*c*o+B**2))
check(sy.diff(n,o)-2*b*s*(rho*B-h*L*c))
check(sy.diff(n,z)-h**2*sy.diff(L,z)*c**2+4*b*z*s*B*(h-b*o))
check(16*n.subs({t:1,o:sy.Rational(1,4)})+b-z*z*((2+b)*(2+3*b)-z*(1+b)*(2+b)**2))
print("Wall and derivative polynomials checked.")
m=F('.736');j=F('.013');g=F('2.014');c0=F('.749')
M=F('1.3')
assert (1+j)/m+2*j*13/m**2+j**2*70/m**3<F('2.1')
assert j/m<F('.018') and 70/m**3<176 and 1/m<F('1.36')
rad=4*(M*F('2.1')+7*F('.018')+F('2.5')*F('.3')*F('.018')**2)
ang=176+F('.006')*F('1.36')+F('.3')*F('1.36')**2
assert rad<12 and ang<177 and 2*(rad+ang)/5000<F('.08')
assert F('1.00001')*M*j*j*4/(F('.99999')*m*m)<F('.002')
assert c0*c0/g**2-F('.08')*F('1.0001')-F('.002')>F('.05')
assert m/2500>F('.00029') and m/5000>F('.00014')
print("Real magnetic sign margins checked.")
def case(b,m,z,y,t):
    f,o,H=sr.build(b,m)
    z=Q(z)
    q=sr.invert(f,z)
    return sr.enclosures(f,o,H,q,z,Q(y),Q(t))
data=case(Q(1,4),5,'1/2','-1/100000','-1/100000')
for key,start,eps in [
        ('t(z,p)','.99999015625000009974341','4e-24'),
        ('Omega(p)','.1249999999963881114','4e-20'),
        ('H(p)','-.1249999999843824080','5e-20'),
        ('p(z,t)','.9999898412698411636126','9e-23'),
        ('power[p,1]','9.8174770419646772451e-7','8e-27')]:
    print(key,data[key])
    assert abs(data[key]-arb(start))<arb(eps)
for b in (Q(1,10000),Q(1,4),Q(1)):
    for z in ['0','1/2','1']:
        a=case(b,1,z,'-1/5000','-7/50000')
        d=case(b,2,z,'-1/5000','-7/50000')
        assert all(d[k].overlaps(a[k]) for k in d)
        assert d['power[p,1]']>0
print('Example balls and edge tests passed at three spins and three radii.')

