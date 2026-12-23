"""Run in a proof directory using a regenerable full reference."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path.cwd()))
from critical import *

def fixed(v):
    z=int((v.mid()*2**128+a('.5')).floor().unique_fmpz())
    assert abs(v-z*rd(2)**-128)<rd(2)**-127
    return z

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    ctx.prec=360
    HERE=Path(__file__).resolve().parent
    stage=int(Path.cwd().parent.name[5:])
    target=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'data'
    target.mkdir(exist_ok=True,parents=True)
    M,n=start()
    z=traces(M)
    c=interpolate(M,z)
    if stage==5:certify(c,wallfunc(M,z))
    else:certify(c)
    v=derivatives(c)
    r0,p0=v[0];r1,p1=v[1]
    for x in (p0[0],p0[1],p1[1]):assert x<rd('1e-22')
    assert p0[1]<rd('1e-26')
    array=np.stack((r0[:,0],r0[:,1],r1[:,1]),axis=1)
    out=dict(stage=stage,bits=128,arrays=[[fixed(w) for w in row] for row in array.T])
    (target/f'power{stage}.json').write_text(json.dumps(out,indent=1)+'\n')
    print("exported stage",stage)

