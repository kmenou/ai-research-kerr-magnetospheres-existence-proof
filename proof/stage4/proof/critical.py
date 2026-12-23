"""Check spin monotonicity and the crossing of the quadratic benchmark."""
from egrid import *
def err(z):
    assert z>=0
    return a(0,z)
def certify(C,n=2048):
    d=derivatives(C)
    blk=np.concatenate([D for D,R in d],axis=1)[:,[0,1,3]]
    tail=np.stack([R for D,R in d]).ravel()[[0,1,3]]
    total=np.array([rd(x) for x in ['5e-12','7e-24','1e-7']])
    assert all(v<u*rd('.001') for v,u in zip(tail,total))
    rad=np.array([err(v+u) for v,u in zip(tail,total)])
    def point(t):
        return mul(vander([t],len(blk)),blk)[0]+rad
    def spin(t):
        b=bfun(t)
        return b,2*b.sqrt()/(1+b)
    def state(t):
        b,s=spin(t)
        k,E,E1=point(t)
        return b,s,k,E,E1,a.pi()*b*E/12
    slope=(abs(blk)*(np.arange(len(blk))**2)[:,None]).sum(axis=0)
    z=np.array([a(2*i+1-n)/n for i in range(n)])
    U=mul(vander(z,len(blk)),blk)+rad+np.array([err(x/n) for x in slope])
    k,E,E1=U.T
    print('derivative majorants',*[x.str(8) for x in slope])
    def report(l,v):
        print(l,'min',min(w.lower() for w in v).str(12),'max',max(w.upper() for w in v).str(12),flush=True)
    for lab,v in [('benchmark',E),('derivative',E1),('right kappa',k[192:])]:report(lab,v)
    assert min(E)>rd('.98') and max(E)<rd('1.06')
    assert min(E1)>rd('-.1') and max(E1)<rd('-.001')
    assert max(k[192:])<0
    for v in ['-1','-.8','0','.5','.8','1']:
        t=rd(v)
        print('sample',v,*[x.str(26) for x in state(t)])
    assert point(a(-1))[1]>1 and point(a(1))[1]<1
    lo,hi=a(-1),a(1)
    for _ in range(100):
        mid=(lo+hi)/2
        if point(mid)[1].mid()>1:lo=mid
        else:hi=mid
    t=(lo+hi)/2
    u=rd('3e-21')
    print('predicted root',t.str(27),'radius',u)
    assert -1<t-u<t+u<1
    l=point(t-u)[1]-1
    r=point(t+u)[1]-1
    print('signed margins',l.lower().str(9),r.upper().str(9))
    assert l>0 and r<0
    b0,a0=spin(t-u)
    b1,a1=spin(t+u)
    print('b bounds',b0.lower().str(30),b1.upper().str(30))
    print('a bounds',a0.lower().str(30),a1.upper().str(30))
    print('northern power at crossing',(a.pi()*b0/12).lower().str(26),(a.pi()*b1/12).upper().str(26))
    print('event tests passed')
    return t
if __name__=='__main__':
    ctx.prec=340
    M,n=start()
    t=perf_counter()
    Z=traces(M)
    v=interpolate(M,Z)
    certify(v)
    print('total',perf_counter()-t,flush=True)

