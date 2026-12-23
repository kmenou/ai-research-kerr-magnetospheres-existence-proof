"""Consistency tests. No large archive required."""
from kerr import *

if not __debug__:raise RuntimeError('use assertions')
def overlaps(a,b):
    for k in a.keys()&b.keys():
        assert a[k].overlaps(b[k]),(k,a[k],b[k])

for j in SETTINGS:
    s=Solution(b=SETTINGS[j][0], stage=j)
    w=Solution(b=SETTINGS[j][1], stage=j)
    assert 0<s.global_values()['P_N']<w.global_values()['P_N']
    assert min(s.global_values()['dP_N/da'],w.global_values()['dP_N/da'])>0
    for b in [s,w]:
        q=b.line(0)
        assert q.O.overlaps(b.Oh/2)
        for r in ['horizon',2,'infinity']:
            pp=q.point(r)
            assert pp['t']==0 and pp['p_t']>0
        for p in (F(1,2**60),F(1,4),F(1,2),F(13,16)**2,1):
            q=b.line(p)
            assert 0<q.O<b.Oh and q.H<0
            assert q.point('horizon')['K']<0 and q.point('infinity')['K']<0
            m=q.point('2')
            assert m['F_ab F^ab / 2']>0 and m['p_t']>0
            if p==1:
                assert 0 in m['p_r'] and m['t']==1
        a=b.line('.55')
        r=a.crossings()
        assert b.rp<r['r_inner']<r['r_outer']
        t=a.point('2')['t']
        estimate=b.invert('2',t.mid().str(28,radius=False))
        assert abs(estimate-arb('.55'))<arb('2e-11')
    print(f'stage {j} endpoints, pole, wall, joins, inversion and crossings OK')
for i,j,b in [(6,3,'0.158750117242'),(3,4,'2/5'),(4,5,'5/8')]:
    s=Solution(b=b,stage=i)
    w=Solution(b=b,stage=j)
    overlaps(s.global_values(),w.global_values())
    for p in [0,'1/10000','.22','.67',1]:
        x,y=s.line(p),w.line(p)
        overlaps(x.loads(),y.loads())
        for r in ['horizon','2','4.4','11','infinity']:
            overlaps(x.point(r),y.point(r))
    print(f'overlap {i} and {j} OK')
for a in ('0','.12','.99999','1'):
    try:Solution(a)
    except ValueError:pass
    else:raise AssertionError(a)
print('All consistency checks passed.')

