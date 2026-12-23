"""Pointwise and weak residual norms, using the radial dependence of dTheta/dzeta."""
from tensor import *
import json
def mesh(blo='.88',bhi='.943',steps=384):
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
Crows=((230, 500, 1500, 4700, 14500, 38000, 74000, 92000), (110, 205, 600, 1600, 4300, 10200, 19200, 24800), (28, 46, 95, 209, 438, 865, 1380, 1650), (8, 11, 18, 32, 55, 98, 136, 165), (4, 5, 6, 7, 9, 11, 14, 17))
def integ(q,mesh0,tau,blo='.88',cr=Crows,cells=None):
    out=[];sup=[]
    cs=rd(blo).sqrt()/4
    grid=rows(q,mesh0,tau)
    for i,row in enumerate(q):
        r=rd(cells[i].r) if cells else a(1)/2**(30-i) if i<30 else rd('.6875') if i==30 else rd('.875') if i==31 else a(1)
        l=rd(cells[i].l) if cells else a(0) if i==0 else r/2 if i<30 else rd([".5",".6875",".875"][i-30])
        C=cr[max(0,i-(len(q)-4)+1)]
        total=a(0);peak=a(0)
        for dx,ax,s,v,w,x,k in grid:
            j0=next(k for k in range(8) if x<=a(1)/2**(7-k))
            co=rd(C[j0] if isinstance(C,tuple) else C)/s
            Q=row[1,k]
            for j,R in enumerate(row[2:,k]):
                z=v**(3+3*(j//4))*w**(j%4)
                if z>0 and R/z<Q:Q=R/z
            up=co*((row[0,k]*Q**3).sqrt().sqrt() if not l else Q)/r.sqrt().sqrt()
            peak=max(peak,up.upper())
            kappa=(cs/(ax*x))**2
            weight=(1+kappa*(r*r-l*l)/(1+kappa*l*l)).log()/kappa
            total+=dx*ax*weight*(co*Q)**2
        assert total.is_finite()
        out.append(total*2)
        sup.append(peak)
    return sum(out).sqrt(),max(sup),out,sup
def read(path):
    d=json.loads(Path(path).read_text())
    assert sorted(map(int,d))==list(range(33))
    v=np.array([d[str(i)][2] for i in range(33)])
    assert v.shape==(33,14,len(radii))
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

