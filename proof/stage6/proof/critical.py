"""Bounds for the normalized power, its derivative, and the pole coefficient."""
from egrid import *
def err(z):
    assert z>=0
    return a(0,z)
def certify(V,n=2048):
    d=derivatives(V)
    # kappa, power divided by the quadratic law, spin derivative of the latter
    blk=np.concatenate([D for D,R in d],axis=1)[:,[0,1,3]]
    tail=np.stack([R for D,R in d]).ravel()[[0,1,3]]
    total=np.array([rd(x) for x in ['1e-7','1e-18','1e-5']])
    assert all(v<u*rd('.001') for v,u in zip(tail,total))
    rad=np.array([err(v+u) for v,u in zip(tail,total)])
    def point(t):
        b=bfun(t)
        k,E,E1=mul(vander([t],len(blk)),blk)[0]+rad
        return [b,2*b.sqrt()/(1+b),k,E,E1,a.pi()*b*E/12]
    slope=(abs(blk)*(np.arange(len(blk))**2)[:,None]).sum(axis=0)
    z=np.array([a(2*i+1-n)/n for i in range(n)])
    U=mul(vander(z,len(blk)),blk)+rad+np.array([err(x/n) for x in slope])
    k,E,E1=U.T
    print('derivative majorants',*[x.str(8) for x in slope])
    for label,v in [('normalized power',E),('derivative',E1),('axial',k)]:
        print(label,'min',min(w.lower() for w in v).str(14),'max',max(w.upper() for w in v).str(14),flush=True)
    for j in range(-2,3):print('sample',j*.5,*[u.str(25) for u in point(a(j)/2)])
    assert min(E)>rd('1') and min(E1)>rd('.001')
    assert min(k)>rd('.001')
    print('low spin tests passed')
if __name__=='__main__':
    ctx.prec=360
    M,n=start()
    t=perf_counter()
    c=interpolate(M,traces(M))
    certify(c)
    print('total',perf_counter()-t)

