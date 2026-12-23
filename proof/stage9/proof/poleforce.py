"""A p-weighted sup residual for each slow interval C through G."""
from continuum import *
from measure import rows
from types import SimpleNamespace
def first_raw(M,N,info):
    G=load(M,first=True)
    c=M.panels[0]
    n,m,cost=info[0]
    U=None
    for j in range(N):
        t=encode([a.cos_pi_fmpq(Q((2*j+1)*k,2*N)) for k in range(len(G))])
        b=bfun(a.cos_pi_fmpq(Q(2*j+1,2*N)))
        V=combine(t,G)
        R=project(c,jet(c,V),b,m,n)
        H=norm(SimpleNamespace(l=1),R)
        v=mul(af(H[:1]),weights(n+8).T)[0]
        U=v if U is None else np.array([max(i.upper(),j.upper()) for i,j in zip(U,v)])
    return U+rd(cost)*2
def check():
    ctx.prec=450
    M,n=start()
    N,R={'C':(94,'3.04'),'D':(88,'3.20'),'E':(86,'3.2'),'F':(86,'3.2'),'G':(86,'3.2'),'H':(84,'3.2')}[chart]
    info,V=modes()
    L,E=error(M,V,rd(R),N)
    U=envelope(M,N,L,E)
    U[0,0]=first_raw(M,N,info)*L+E[0]
    for t in ['.053','.077']:
        D=mesh(bfun(-1),bfun(1))
        grid=rows(U,D,t)
        v=[]
        for j,c in enumerate(M.panels):
            q=max((40*U[j,0,k]/s).upper() for _,_,s,v0,w,x,k in grid)
            v.append(q*(1 if not c.l else 2)/(rd(c.r)**2*bfun(-1)))
        print('sup(rD/(b p))',chart,t,max(v).str(9),'panels',*(u.str(3) for u in v),flush=True)
if __name__=='__main__':check()

