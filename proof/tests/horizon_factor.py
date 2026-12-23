"""Exact rational regression test for the magnetic divided difference."""
from fractions import Fraction as R
from itertools import product
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root=Path(__file__).resolve().parents[1]
name=Path(sys.argv[1]) if len(sys.argv)>1 else root/'stage3'/'geometry'/'shapes.hpp'
assert 'if(i==7)S8=S16;' in name.read_text().replace(' ','')
def test(b,v,p):
    X=v**8
    h=(1+b)/2
    z=(1+b)*X**2/(1+b*X**2)
    beta=b*z/(1+b)
    A2=h**2*X**2*(1-X)*(1-b*X)/(1+b*X**2)**2
    S8=S16=0
    for i in range(16):
        S16=S16*v+1
        if i==7:S8=S16
    assert (1-v)*S8==1-X and (1-v)*S16==1-X**2
    invh=(1+b*X**2)**2/(h**2*X**2*(1-b*X)*S8)
    assert invh*A2==1-v
    # Arbitrary polynomial data with nonzero divided differences.
    u=R(-1,9)
    V=lambda v:(v**2-4*v-2)/R(13)
    W=lambda v:(v**3+v-1)/R(11)
    F=1+b*(u+X**2*V(v))
    Fi=1+b*(u+V(1))
    w=1+b*(u+X**2*W(v))
    wi=1+b*(u+W(1))
    S=F*(2-p*F)
    Si=Fi*(2-p*Fi)
    q=w*(1/S-beta*p)
    qi=wi*(1/Si-b*p/(1+b))
    bh=-b*S16/((1+b)*(1+b*X**2))
    Fh=b*(X**2*(V(v)-V(1))/(1-v)-S16*V(1))
    wh=b*(X**2*(W(v)-W(1))/(1-v)-S16*W(1))
    qh=wh*(1/S-beta*p)-wi*(Fh*(2-p*(F+Fi))/(S*Si)+bh*p)
    assert qh*invh*A2==q-qi
    return int(qh!=0 and S8!=1)
L=tuple(map(R,('1/100','3/20','2/5','5/8','89/113','999/1000')))
n=sum(test(*z) for z in product(L,repeat=3))
assert n==len(L)**3
print('Magnetic radial factors passed',n,'nontrivial exact rational tests')

