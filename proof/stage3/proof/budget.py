"""Bounds at individual flux panels, and corresponding integrated source."""
from continuum import *
def sweep(M,n,L,E,tau='.04',report=True):
    U=envelope(M,n,L,E)
    m=mesh()
    h,r,A,B=integ(U,m,tau,cr=('76','34'))
    avg=a(0)
    costs=[]
    for i,v in enumerate(B):
        y=a(2)**(i-30)
        p=y*y
        C=v*y.sqrt().sqrt()
        w=max(avg.upper(),C.upper())
        if i==0:avg=C
        else:avg=(avg+3*C)/4
        costs.append((C,w))
        if report:
            print(i,'r %.4g avg %.4g norm %.4g rel %.4g'%(float(C),float(w),float(w*4/p),float(w*8/y**3)),flush=True)
    return costs
if __name__=='__main__':
    ctx.prec=221
    M,k=start();V=modes()[1]
    n=108
    L,E=error(M,V,rd('4.2'),n)
    vals=sweep(M,n,L,E,".04")
    for i in range(11,19):
        p=a(2)**(2*(i-31))
        assert all(q<rd("2.e-13")*p for q in vals[i])
    print("local pressure residual passed")

