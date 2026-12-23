#!/usr/bin/env python3
"""Half-power label and polar opening angles on the finite Kerr branch.
Use --a for positive spin or --b for the parameter 4 Omega_H^2.
"""
import argparse
from kerr import Solution,checkfile,require,A,arb,err,basis,fold,SETTINGS
from functools import lru_cache

@lru_cache(4)
def series(k):
    z=checkfile(f'median{k}.json')
    require(z['bits']==120 and z['stage']==k and len(z['rows'])==128,'invalid median table')
    require(all(len(row)==3 for row in z['rows']),'invalid median shape')
    return [[A(n)*A(2)**-120 for n in col] for col in zip(*z['rows'])]
def median(sol):
    """Return a dictionary of balls. Angles are degrees, measured from the axis."""
    cc=series(sol.stage)
    values=basis(sol.varpi,128)
    p,o,i=[fold(values,c)+err('1e-21') for c in cc]
    angle=lambda t:(1-t).acos()*180/A.pi()
    return dict(p_median=p,t_horizon=i,angle_horizon=angle(i),t_infinity=o,angle_infinity=angle(o))
def verify():
    for i,j,b in [(6,3,'0.158750117242'),(3,4,'2/5'),(4,5,'5/8')]:
        A1=median(Solution(b=b,stage=i))
        A2=median(Solution(b=b,stage=j))
        assert all(A1[key].overlaps(A2[key]) for key in A1)
    for i in SETTINGS:
        for b in SETTINGS[i][:2]:
            s=Solution(b=b,stage=i)
            m=median(s)
            assert arb('.653')<m['p_median']<arb('.659')
            assert arb(55)<m['angle_horizon']<m['angle_infinity']<arb(70)
    a1=median(Solution(a='.4931224775'))
    a2=median(Solution(a='.91932090265'))
    assert arb('69.7166124955919273')<a1['angle_infinity']<arb('69.7166124955919275')
    assert arb('.658245370680612488')<a2['p_median']<arb('.658245370680612490')
    print('Half-power tables passed the endpoint, overlap and peak tests.')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    spin=parser.add_mutually_exclusive_group(required=True)
    spin.add_argument('--a')
    spin.add_argument('--b')
    spin.add_argument('--test',action='store_true')
    q=parser.parse_args()
    if q.test:
        if not __debug__:raise RuntimeError('enable assertions')
        verify()
    else:
        s=Solution(a=q.a,b=q.b)
        for k,x in median(s).items():print(k,x.str(24))

