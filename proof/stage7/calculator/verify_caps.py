"""Cross checks of the optional cap and half-speed calculator."""
from caps import *
from kerr import SETTINGS
import sys
if not __debug__:raise RuntimeError('use assertions')

def majority(a):
    s=Solution(a=a)
    return 2*cap_power(s,boundary(s))-s.global_values()['P_N']

if __name__=='__main__':
    if sys.argv[1:]==['search']:
        l,h=bracket(majority,F('.985'),F('.99'),52)
        print('power majority',l,h,float(l),float(h),flush=True)
        assert majority(l)<0<majority(h)
        for x in [l,h]:
            s=Solution(a=x)
            print('majority',float(x),majority(x),enclose(boundary(s)),s.global_values()['P_N'],flush=True)
        sys.exit()
    for i in SETTINGS:
        s=Solution(b=SETTINGS[i][1],stage=i)
        for p in ['0','1e-22','1e-16','.008','1/8','1/4','1/2','.714','1']:
            h=s.line(p);f,g,o,v=ends(s,p)
            assert f.overlaps(h.f0) and g.overlaps(h.fi)
            assert o.overlaps(h.qo) and v.overlaps(h.qi)
        for e in ['horizon','infinity']:
            assert enclose(cap(s,'1/3',e)).overlaps(s.invert(e,'1/3'))
        vals=[luminosity(s,t) for t in [0,'1/64','1/4','1/2','3/4',1]]
        assert all(x<y for x,y in zip(vals,vals[1:]))
        assert vals[-1].overlaps(s.global_values()['P_N'])
        assert vals[-1].rad()<arb('5e-17')
        i0=boundary(s)
        if i0[0] not in (0,1):
            assert gap(s,i0[0])<0<gap(s,i0[1])
        print('stage',i,'total checked',vals[-1].str(19),enclose(i0).str(12),flush=True)
    h=transition(F(1,2))
    assert gap(Solution(a=h[0]),'1/2')>0>gap(Solution(a=h[1]),'1/2')
    assert F('.97729501839532')<h[0]<=h[1]<F('.97729501839535')
    print('midpoint flip',enclose(h).str(18),flush=True)
    for a,sg in [('.98577886141858',-1),('.98577886141862',1)]:
        x=sg*majority(a)
        print('majority signed margin',a,x.lower().str(15),x.upper().str(15),flush=True)
        assert x>arb('1e-13')
    print('Cap checks passed.')

