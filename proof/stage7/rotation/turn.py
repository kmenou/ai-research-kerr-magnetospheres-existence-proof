"""Trial spin derivative near half speed. Run from each stage3,4,5 proof directory."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
from band import hull, panel, Poly, ctx, a, rd, traces, start, bfun
from observable import powers,basis,np,mul
def part(c,Z,cen,rho):
    U=powers(c.n+1,cen,rho)
    W=powers(len(Z)).T
    m=rd(c.r+c.l)/2+cen*rd(c.r-c.l)/2
    h=rho*rd(c.r-c.l)/2
    out=[]
    for d in basis(c,Z)[::2]:
        B=mul(mul(U,d),W)
        G=np.arange(1,len(B))[:,None]*B[1:]/(2*h*h)
        out.append(([Poly(x.tolist()) for x in B],[Poly(x.tolist()) for x in G],Poly([0])))
    return out,m,h
def at(c,V,t):
    m,h=rd(c.l+c.r)/2,rd(c.r-c.l)/2
    if isinstance(V,tuple):V,m,h=V
    r=m/h
    beta=bfun(t)
    if i==3:
        g=rd(71)/200
        bd=2*g*rd('.35')/(1+g+(g-1)*rd('.35')*t)**2
    elif i==4:bd=a(1)/8
    else:bd=rd(32040)/(625+53*t)**2
    rows=[]
    for B,K,D in V:
        T=lambda row:Poly([x(t) for x in row])
        B1=T(B)
        K1=T(K)
        rows.append((1+B1*beta,K1*beta,D(t)*beta,
              B1*bd+T([x.derivative() for x in B])*beta,
              K1*bd+T([x.derivative() for x in K])*beta,
              D(t)*bd+D.derivative()(t)*beta))
    def value(Y):
        y=m+h*Y
        p=y*y
        ans=[]
        for j,(F,G,D,Fs,Gs,Ds) in enumerate(rows):
            f=F(Y);fp=D+G(Y)/(r+Y)
            fs=Fs(Y);fps=Ds+Gs(Y)/(r+Y)
            S=f*(2-p*f);Ss=2*(1-p*f)*fs
            H=(f*f+2*fp)/(2*S)
            Hs=(f*fs+fps-H*Ss)/S
            if j:
                H-=beta*(f+p*fp)/(1+beta)
                Hs-=beta*(fs+p*fps)/(1+beta)+bd*(f+p*fp)/(1+beta)**2
            Fy=2*y*fp
            fpy=(G.derivative()(Y)*(r+Y)-G(Y))/(h*(r+Y)**2)
            Sy=2*(1-p*f)*Fy-2*y*f*f
            Hy=(f*Fy+fpy-(f*f+2*fp)*Sy/(2*S))/S
            if j:Hy-=beta*(2*Fy+p*fpy)/(1+beta)
            ans.append((H,Hs,y*Hy/2))
        return y,ans[0][0]-ans[1][0],ans[0][1]-ans[1][1],ans[0][2]-ans[1][2]
    return value
def verify(c,V,k):
    lo=[rd('.76'),rd('-.608'),a(-1)][i-3];hi=a(1)
    y0=rd([0,'.17','.60'][i-3])
    target=rd(['-.044','-.032','-.030'][i-3])
    counts=[0,0,0,0]
    def spin(l,r,depth):
        assert depth<28,(k,l,r,counts)
        f=at(c,V,hull(l,r))
        counts[0]+=1
        def sub(L,H,j):
            counts[1]+=1
            y,u,d,v=f(hull(L,H))
            if u>rd('.00001') or u<rd('-.00001'):
                counts[2]+=1;return True
            if y>y0 and d<target and v<rd('.190'):
                counts[3]+=1;return True
            if j>=min(depth+3,16):return False
            a0=(L+H)/2
            return sub(L,a0,j+1) and sub(a0,H,j+1)
        if not sub(a(-1),a(1),0):
            m=(l+r)/2;spin(l,m,depth+1);spin(m,r,depth+1)
    spin(lo,hi,0)
    print('panel',k,'spins calls nonzero derivative',*counts,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    ctx.prec=420
    M,n=start()
    i={789:3,803:4,849:5}[M.n]
    Z=traces(M)
    for k in list(map(int,sys.argv[1:])) or reversed(range(11,len(M.panels))):
        c=M.panels[k]
        if i==4 and c.last:
            for j in range(4):verify(c,part(c,Z,a(2*j-3)/4,a(1)/4),k)
        else:verify(c,panel(c,Z),k)
    print('Passed spin derivative tests',i)
