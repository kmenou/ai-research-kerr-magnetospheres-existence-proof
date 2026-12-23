"""Validated signs, localization and luminosity interval on the connected branch."""
from egrid import *
def err(z):
    assert z>=0
    return a(0,z)
def certify(V,n=2048):
    d=derivatives(V)
    # kappa, efficiency, kappa', efficiency', efficiency''
    blk=np.concatenate([D for D,R in d],axis=1)[:,[0,1,2,3,5]]
    tail=np.stack([R for D,R in d]).ravel()[[0,1,2,3,5]]
    total=np.array([rd(x) for x in ['3.7e-12','6e-24','.0011','8.5e-14','.0024']])
    assert all(v<u*rd('.001') for v,u in zip(tail,total))
    rad=np.array([err(v+u) for v,u in zip(tail,total)])
    def point(t):
        return mul(vander([t],len(blk)),blk)[0]+rad
    def rg(t):
        b=bfun(t)
        return b,2*b.sqrt()/(1+b)
    # derivative of the polynomial using |T_k'|<=k^2
    slope=(abs(blk)*(np.arange(len(blk))**2)[:,None]).sum(axis=0)
    def cover(t):
        b,s=rg(t)
        vals=point(t)
        return [b,s,*vals,a.pi()*b*vals[1]/12]
    z=np.array([a(2*i+1-n)/n for i in range(n)])
    U=mul(vander(z,len(blk)),blk)+rad+np.array([err(x/n) for x in slope])
    k,E,k1,E1,E2=U.T
    def parts(lo,hi,X,der,zero):
        l,h=int((lo+1)*n/2),int((hi+1)*n/2)
        assert a(2*l-n)/n==lo and a(2*h-n)/n==hi
        return X[:l],X[h:],der[l:h]
    print('derivative majorants',*[x.str(8) for x in slope])
    def report(l,v):
        print(l,'min',min(w.lower() for w in v).str(12),'max',max(w.upper() for w in v).str(12),flush=True)
    U0,U1,U2=parts(.75,.8125,k,k1,0)
    W0,W1,W2=parts(.125,.25,E1,E2,0)
    for l,v in [('efficiency',E),('efficiency derivative',E1),('left kappa',U0),('right kappa',U1),('near kappa prime',U2),('left E prime',W0),('right E prime',W1),('near E second',W2)]:report(l,v)
    for i,x in enumerate(['left','right']):print(x,*[u.str(18) for u in cover(a(2*i-1))])
    assert min(E)>rd('1') and min(E1)>rd('-.1')
    assert min(U0)>0 and max(U1)<0 and max(U2)<0
    assert min(W0)>0 and max(W1)<0 and max(W2)<0
    # Bisection here only predicts the centers. Check containment by evaluation.
    def test(i,w):
        lo,hi=a(-1),a(1)
        for _ in range(82):
            mid=(lo+hi)/2
            if point(mid)[i].mid()>0:lo=mid
            else:hi=mid
        t=(lo+hi)/2
        u=rd(w)
        print('predict',t.str(22),'bracket radius',w,flush=True)
        print('signed margins',point(t-u)[i].lower().str(10),point(t+u)[i].upper().str(10),flush=True)
        assert point(t-u)[i]>0 and point(t+u)[i]<0
        b0,a0=rg(t-u)
        b1,a1=rg(t+u)
        print('b bounds',b0.lower().str(24),b1.upper().str(24))
        print('a bounds',a0.lower().str(24),a1.upper().str(24))
        b,s=rg(t)
        vals=point(t)
        X=[z+err(d*u) for z,d in zip(vals,slope)]
        if i==3:
            assert abs(X[4])<rd('.1')
            X[1]=vals[1]+err(rd('.05')*u**2)
        P=a.pi()/12*b0.union(b1)*X[1]
        print('enclosure',i)
        for label,v in zip(['kappa','eff','kappa-prime','eff-prime','eff-second','power'],[*X,P]):
            print(label,v.lower().str(28),v.upper().str(28))
        return t
    test(0,'1.5e-10')
    test(3,'5e-12')
    for t in [rd(j) for j in ['0','0.2','0.6','0.8','0.9']]:
        print('sample',t.str(5),*[r.str(19) for r in cover(t)])
    print('event tests passed')
if __name__=='__main__':
    ctx.prec=340
    M,n=start()
    t=perf_counter()
    c=interpolate(M,traces(M))
    certify(c)
    print('total',perf_counter()-t)

