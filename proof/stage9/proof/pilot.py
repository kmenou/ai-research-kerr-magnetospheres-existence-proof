"""Single-spin study with radial and angular alias bounds."""
from tensor import *
import json
def nextn(n):
    return min(k*2**j for k in (1,3,5,7,9,11,13,15) for j in range(11) if k*2**j>=n)
def choose(c,rad,ang,goal='2e-43'):
    if c.l:ang=np.r_[ang[0],ang]
    g=rd(goal)/rd(c.r)**2
    n=nextn(max(64,n_tail(rad,g)))
    m=nextn(max(c.n+1,n_tail(ang,g)))
    assert n<len(rad)
    alias=2*12000*rd(c.r)**2*((rad[n] if n<len(rad) else a(0))+(ang[m] if m<len(ang) else a(0)))
    assert alias<rd('1e-35') and m<500 and n<4096
    return n,m,upper(alias)
def pilot(M,g,sel,name=None):
    t1=perf_counter()
    g=encode(g)
    data={}
    for i in sel:
        t=perf_counter()
        c=M.panels[i]
        T=jet(c,g[c.sl])
        U=masses(T)
        Q=[af(P if 3<=k<=8 else P[:,:1]) for k,P in enumerate(U)]
        rad,ang=[totals(M,Q,c,d,rd(radii[-1])) for d in [True,False]]
        n,m,alias=choose(c,rad,ang)
        v=row(c,T,rd(M.bf),n,m,alias)
        data[i]=v
        print(i,n,m,'alias',alias,*(('%.2g'%float(z[5])) for z in v[2]),'%.3f %.3f'%(perf_counter()-t,perf_counter()-t1),flush=True)
    if len(data)==31 and name:Path(name).write_text(json.dumps(data,indent=1)+'\n')
if __name__=='__main__':
    ctx.prec=498
    M,g=restore('../../tmp9/trials/'+sys.argv[1]+'.json')
    pilot(M,g,list(map(int,sys.argv[2:])) or range(31),'../../tmp9/dev/'+sys.argv[1]+'.res')

