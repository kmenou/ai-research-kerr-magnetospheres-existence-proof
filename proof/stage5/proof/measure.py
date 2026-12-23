"""Pointwise and weak residual norms, using the radial dependence of dTheta/dzeta."""
from tensor import *
import json
def mesh(blo='.622',bhi='.788',steps=384):
    b0,b1=rd(blo),rd(bhi)
    a0=2*b0.sqrt()/(1+b0)
    e0,e1=[(1-b)/(1+b) for b in [b1,b0]]
    x=[a(j)/steps for j in range(steps+1)]
    x[1:1]=[a(1)/(2**k) for k in range(48,8,-1)]
    c=rd('.9949')
    out=[]
    for l,r in zip(x,x[1:]):
        # e*((1-l^2)/2+r/10)/(0.98 * ((l+e(1+l^2)/2)^2+a0^2*l^2))
        # split range only in e in alpha estimate.
        ax=a(0)
        for j in range(16):
            f=e0+(e1-e0)*j/16
            z=(f+(e1-e0)/16)*((1-l*l)/2+r/10)/(rd('.980')*((l+f*(1+l*l)/2)**2+a0**2*l*l))
            ax=max(ax,z.upper())
        def root(z):return z.sqrt().sqrt().sqrt()
        vm=root((1+e1)*l/(l+e1*(1+l*l)/2))
        vp=max(root((1+e)*r/(r+c*e*(1+r*r)/2)).upper() for e in [e0,e1])
        ds=(sum(vp**j for j in range(1,9))*(1-b0*vm**8)/(64*c)).sqrt()
        S=c*sum(vm**j for j in range(8))
        out.append((r-l,ax,S,vm,max(1-vp,a(0)),r,ds))
    return out
def rows(q,mesh,tau):
    # choose weights separately on radial intervals
    out=[]
    for dx,ax,S,vm,w,r,ds in mesh:
        lim=(rd(tau)*ds).exp()
        k=next(j for j,z in enumerate(radii) if rd(z)>lim)
        out.append((dx,ax,S,vm,w,r,k))
    return out
Crows=((30,38,64,128,300,690,1300,1650),(24,30,46,86,186,390,710,880),(10,12,16,26,48,86,134,164),(4,4,4,4,5,6,7,8))
def integ(q,mesh0,tau,blo='.622',cr=Crows):
    out=[];sup=[]
    cs=rd(blo).sqrt()/4
    grid=rows(q,mesh0,tau)
    for i,row in enumerate(q):
        r=a(1)/2**(30-i) if i<30 else rd('.8125') if i==30 else a(1)
        C=cr[max(0,i-28)]
        total=a(0);peak=a(0)
        for dx,ax,s,v,w,x,k in grid:
            j0=next(k for k in range(8) if x<=a(1)/2**(7-k))
            co=rd(C[j0] if isinstance(C,tuple) else C)/s
            up=co*(row[0,k]*row[1,k]**3).sqrt().sqrt()/r.sqrt().sqrt()
            peak=max(peak,up.upper())
            Q=row[1,k]
            for j,R in enumerate(row[2:,k]):
                z=v**(3+3*(j//4))*w**(j%4)
                if z>0 and R/z<Q:Q=R/z
            Z2=a(1) if not i else 1/(1+(cs*r/2/(ax*x))**2)
            total+=dx*ax*Z2*(co*Q)**2
        assert total.is_finite()
        out.append(r*r*total*2)
        sup.append(peak)
    return sum(out).sqrt(),max(sup),out,sup
def read(path):
    d=json.loads(Path(path).read_text())
    assert sorted(map(int,d))==list(range(32))
    v=np.array([d[str(i)][2] for i in range(32)])
    assert v.shape==(32,14,len(radii))
    V=np.array([rd(str(t)) for t in v.flat],object).reshape(v.shape)
    assert all(x>0 for x in V.flat)
    return V
def show(q):
    m=mesh()
    for t in ['.046','.055','.062','.070','.075','.077','.079','.083']:
        h,r,L,S=integ(q,m,t)
        print(t,float(h.upper()),float(r.upper()),'largest',np.argmax(np.array(L,float)),np.argmax(np.array(S,float)),flush=True)
        if t=='.070':print(' '.join('%.2g'%float(j.sqrt()) for j in L),flush=True)
if __name__=='__main__':
    ctx.prec=171
    show(read(sys.argv[1]))

