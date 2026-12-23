"""Test the two power laws, polar slope and equatorial rate."""
from egrid import *
def err(z):
    assert z>=0
    return a(0,z)
def spin(t):
    b=bfun(t)
    return b,2*b.sqrt()/(1+b)
def db(t):
    return rd(8064)/(400+51*t)**2
def report(l,v):
    print(l,'min',min(w.lower() for w in v).str(15),'max',max(w.upper() for w in v).str(15),flush=True)

def wallfunc(M,Z):
    A=basis(M.panels[-1],Z)
    # At the right angular endpoint F=1 identically, and W is the
    # difference of rates from 1/2 in units of Omega_H.
    C=A[[1,3]].sum(axis=1).T
    D=cder(C)
    assert all(0 in q for q in A[[0,2]].sum(axis=1).flat)
    from flint import arb_poly
    W=[arb_poly(x.tolist()) for x in mul(powers(len(C)),np.hstack((C,D))).T]
    def calc(t,show=False):
        b=bfun(t)
        bp=db(t)
        z,w,zt,wt=[q(t) for q in W]
        o=1+b*z
        i=(1+b*w)/(1+b)
        op=bp*z+b*zt
        ip=(bp*(w-i)+b*wt)/(1+b)
        if show:print('wall slopes',o.str(23),i.str(23))
        return (o-i)/(2*(o+i))+err(rd('1e-13')),(i*op-o*ip)/(o+i)**2
    return calc

def certify(C,wall,n=2048):
    d=derivatives(C)
    blk=np.concatenate([D for D,R in d],axis=1)[:,[0,1,3]]
    tail=np.stack([R for D,R in d]).ravel()[[0,1,3]]
    total=np.array([rd(x) for x in ['1e-9','2e-22','3e-5']])
    assert all(v<u*rd('.001') for v,u in zip(tail,total))
    rad=np.array([err(v+u) for v,u in zip(tail,total)])
    def point(t):
        return mul(vander([t],len(blk)),blk)[0]+rad
    def state(t):
        b,s=spin(t)
        k,E,E1=point(t)
        W,W1=wall(t)
        ds=db(t)*(1-b)/(b.sqrt()*(1+b)**2)
        return b,s,k,E,E1,a.pi()*b*E/12,W,W1,W1/ds
    slope=(abs(blk)*(np.arange(len(blk))**2)[:,None]).sum(axis=0)
    z=np.array([a(2*j+1-n)/n for j in range(n)])
    U=mul(vander(z,len(blk)),blk)+rad+np.array([err(x/n) for x in slope])
    k,E,E1=U.T
    t=z+err(a(1)/n)
    b=bfun(t)
    p1=db(t)*E+b*E1
    w,v=zip(*(wall(q) for q in t))
    print('derivative majorants',*[x.str(8) for x in slope])
    for lab,q in [('benchmark',E),('derivative',E1),('axial',k),('12P/pi slope',p1),('wall',w),('trial wall slope',v)]:
        report(lab,q)
    for u in ['-1','-.8','0','.5','.8','1']:
        print('sample',u,*[x.str(29) for x in state(rd(u))])
    for theta in ['.993','.994','.995','.996','.997','.998','.9981']:
        s=rd(theta)
        b0=(s/(1+(1-s*s).sqrt()))**2
        t0=(400*b0-336)/(63-51*b0)
        assert -1<t0<1
        result=state(t0)
        print('at spin',theta,'b,k,E,Es,P,W,trial-Ws,trial-Wa',*(x.str(26) for x in (result[0],*result[2:])))
    assert min(E)>rd('.80') and max(E)<rd('.95')
    assert min(E1)>rd('-.2') and max(E1)<rd('-.001')
    assert min(p1)>rd('.0003')
    assert max(k)<rd('-.06')
    print('observables passed')
if __name__=='__main__':
    ctx.prec=360
    M,n=start()
    t=perf_counter()
    Z=traces(M)
    wall=wallfunc(M,Z)
    print('wall',wall(a(1)),flush=True)
    v=interpolate(M,Z)
    certify(v,wall)
    print('total',perf_counter()-t,flush=True)

