"""Validated tensor DCT-II of a cleared polynomial and rigorous alias tails."""
from tail import *
from time import perf_counter
@lru_cache(None)
def grid(n):
    vals=np.array([a.cos_pi_fmpq(Q(i,2*n)) for i in range(4*n)],object)
    i=np.arange(n)
    A=vals[((2*i[:,None]+1)*i[None,:])%(4*n)]
    V=(A[:,1]+1)/2
    return V,A
def valnodes(N,M,c,T,n,m):
    vx,Ax=grid(n)
    vy,Ay=grid(m)
    y=rd(c.l)+rd(c.r-c.l)*vy[:,None]
    A=mat(Ay[:,:c.n+1])
    R=mat(Ax[:,:M.m-1].T)
    V=[]
    for k,v in enumerate(T):
        u=A*mat(v)
        if v.shape[1]>1:u=u*R
        z=arr(u)
        V.append(z/y if k in (2,5,11) and c.l else z)
    P=poly(rd(M.bf),vx[None,:]**M.s,y**2,*V)
    if c.l:P=P*(y/rd(c.r))
    return P
def transform(P):
    m,n=P.shape
    Az=mat(grid(m)[1].T)
    Au=mat(grid(n)[1])
    q=arr(Az*mat(P)*Au)*(a(4)/(m*n))
    q[0]/=2;q[:,0]/=2
    return q
def vtimes(Q):
    R=np.full((Q.shape[0],Q.shape[1]+1),a(0),object)
    R[:,:-1]=Q
    return (R+cmul(R.T).T)/2
def bound(t,radial,angular,c,rho,k=3):
    m,n=t.shape
    # Exact polynomial is known divisible by v-1. The DCT polynomial
    # is divided after subtracting the value on v=1.
    U=endq(t.T).T
    maxdeg=len(radial)-1
    P=radial[n] if n<len(radial) else a(0)
    P+=angular[m] if m<len(angular) else 0
    alias=4*maxdeg**2*P
    ans=[];rnd=[]
    for j in range(k+1):
        W=np.cumprod(np.array([a(1)]+[rho]*(U.shape[1]-1),object))
        ans.append(float(((abs(U).sum(axis=0)*W).sum()+alias*rho**j).upper()))
        if j!=k:U=vtimes(U)
    return ans,float(alias.upper())
def work(M,g,i):
    t0=perf_counter()
    c=M.panels[i]; T=coeffs(M,g,c)
    rho=rd('1.053')
    A=totals(M,T,c,True,rho); B=totals(M,T,c,False,rho)
    # Extra angular y/r to make a polynomial on positive lower panels.
    if c.l:B=np.r_[B[0],B]
    goal=rd('1e-46')/a(c.r)**2
    n=n_tail(A,goal);m=n_tail(B,goal)
    n=((n+15)//16)*16;m=((m+7)//8)*8
    def t():return round(perf_counter()-t0,2)
    print('tail',i,n,m,t(),flush=True)
    P=valnodes(1,M,c,T,n,m)
    print('evaluated',t(),flush=True)
    u=transform(P)
    print('transform',t(),flush=True)
    for R in (rho,rd('1.039'),a(1)):
        z,e=bound(u,A,B,c,R,6)
        print('r %.3f'%(float(R)),i,'scaled by y^2',' '.join('%.1e'%(c.r**2*j) for j in z),'alias %.1e'%(c.r**2*e),t(),flush=True)
if __name__=='__main__':
    ctx.prec=264
    M,g=restore('../../tmp2/test/'+sys.argv[1]+'.json')
    for i in list(map(int,sys.argv[2:])) or range(len(M.panels)):
        work(M,g,i)
        grid.cache_clear()

