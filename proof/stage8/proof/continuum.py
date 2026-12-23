"""Polynomial tails and Lebesgue constants on the entire parameter interval."""
from enclose import *
from measure import mesh,integ,read
def radialdegree(M):
    r=Major(AP([a(0)]*M.s+[a(1)]))
    p=Major(AP([a(0)]*(M.m-2)+[a(1)]))
    c=Major(a(1))
    return len(poly(c,r,c,*([c]*3+[p]*6+[c]*3)).f)-1
def ellipse(M,V,R):
    s=(R+1/R)/2
    c,t=param();x=t*s
    assert R>1 and 1>x
    b=(c*(1+x)/(1-x))**2
    P=V[:,:,9:21]*np.array([R**k for k in range(len(V))],object)[:,None,None]
    U=P.sum(axis=0)
    D=radialdegree(M)
    assert D<8000
    o=[]
    for c,t in zip(M.panels,U):
        if c.l:
            for j in [2,5,11]:t[j]/=rd(c.l)
        v=poly(Major(b),Major(rd(radii[-1])**M.s),Major(rd(c.r)**2),*[Major(w) for w in t])
        assert len(v.f)==1
        o.append(2*D**2*rd(c.r)**2*abs(v.f[0]))
    return np.array(o,object)
def survey(M,T):
    for a0 in ('1.55','1.75','1.95','2.12','2.27','2.38','2.5','2.6','2.67','2.73','2.8','2.86','2.92','2.98','3.04','3.12','3.2','3.4','3.6','3.9','4.2','4.6'):
        R=rd(a0)
        if not param()[1]*(R+1/R)<2:break
        val=ellipse(M,T,R)
        print(a0,'mass %.3e'%float(max(val)),'at',np.argmax(np.array(val,float)),'orders',*[round(float((max(val)/rd(goal)*11/(1-1/R)).log()/R.log()),1) for goal in ['1e-34','1e-36','1e-38']])
def basis(n,j):
    return [a.cos_pi_fmpq(Q((2*j+1)*i,2*n)) for i in range(n)]
def lebesgue(n,m=8192):
    # Lebesgue bound by cosine differentiation and sampling.
    i=np.arange(n)
    G=np.array([basis(n,j) for j in range(n)],object)
    v=np.array([a.cos_pi_fmpq(Q(j,m)) for j in range(2*m)],object)
    w=np.arange(m+1,dtype=int)
    P=v[(w[:,None]*i[None,:])%(2*m)]
    P[:,0]=a('.5')
    # Limit simultaneous use of Arb memory
    h=a(0)
    for x in np.array_split(P,12):
        q=mul(x,G.T)*(a(2)/n)
        h=max(h,max(a0.upper() for a0 in abs(q).sum(axis=1)))
    L=h+a.pi()*a(2*sum(j*j for j in range(n))).sqrt()/(2*m)
    print('Lebesgue',n,h.str(9),L.str(9),flush=True)
    return rd(upper(L))
def error(M,V,R,n):
    L=lebesgue(n)
    U=ellipse(M,V,R)
    tail=U*(1+L)*2*(1/R)**n/(1-1/R)
    print('max ellipse',max(U).str(10),'tail',max(tail).str(10),'R',R,'N',n,flush=True)
    return L,tail
def path(n,j):return work/f'n{n}_{j}.json'
def spin(M,G,info,n,j):
    t=perf_counter()
    T=encode([a.cos_pi_fmpq(Q((2*j+1)*k,2*n)) for k in range(len(G))])
    b=bfun(a.cos_pi_fmpq(Q(2*j+1,2*n)))
    U=combine(T,G)
    data={}
    for i,c in enumerate(M.panels):
        X=jet(c,U[c.sl])
        data[i]=row(c,X,b,*info[i])
    path(n,j).write_text(json.dumps(data)+'\n')
    print('node',n,j,'b',b.str(10),'elapsed',round(perf_counter()-t,2),flush=True)
def run(M,n,V,args):
    G=load(M);t=perf_counter()
    for j in args:
        assert 0<=j<n
        spin(M,G,V,n,j)
    print('total',round(perf_counter()-t,2),flush=True)
def envelope(M,n,L,tail,sel=None):
    z=[]
    for j in list(sel) if sel is not None else range(n):
        v=read(path(n,j),count())
        b=bfun(a.cos_pi_fmpq(Q(2*j+1,2*n)))
        z.append(v)
    V=np.stack(z)
    U=V.max(axis=0)
    # max with Arb can select overlapping intervals. Force upper endpoints.
    U=np.asarray([max(x.upper() for x in col) for col in V.reshape(len(z),-1).T],object).reshape(U.shape)
    U*=L
    U+=tail[:,None,None]*np.array([1,1,2,2,2,2],object)[None,:,None]
    return U
def show(U):
    grid=mesh(bfun(-1),bfun(1))
    for t in ('.048','.053','.065','.072','.077','.079','.083'):
        h,r,A,B=integ(U,grid,t,blo=bfun(-1),cr=('40','40'))
        h=h/dfun(-1).sqrt()
        print(t,h.str(14),r.str(14),'argmax',np.argmax(np.array(A,float)),np.argmax(np.array(B,float)),flush=True)
        if t=='.077':
            print('panel contributions',' '.join(x.sqrt().str(5) for x in A))
            print('panel suprema',' '.join(x.str(5) for x in B))
            out=h,r
    return out
if __name__=='__main__':
    ctx.prec=490
    M,j=start()
    task=sys.argv[1]
    if task=='leb':lebesgue(int(sys.argv[2]));sys.exit()
    info,V=modes()
    if task=='run':run(M,int(sys.argv[2]),info,list(map(int,sys.argv[3:])))
    else:
        ctx.prec=221
        if task=='survey':survey(M,V)
        elif task in ('alpha','few','final'):
            n=int(sys.argv[2]);R=rd(sys.argv[3])
            L,E=error(M,V,R,n)
            if task!='alpha':
                U=envelope(M,n,L,E,list(map(int,sys.argv[4:])) if task=='few' else None)
                h,r=show(U)
                if task=='final':
                    assert h<rd('3.5e-25') and r<rd('5e-16')
                    print('residual check passed')
        else:raise ValueError(task)

