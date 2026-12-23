"""Real residual bound for angular comparison at the trial roots."""
from continuum import *
if __name__=='__main__':
    ctx.prec=217
    M,j=start();A,B=modes()
    n=108
    sel=list(map(int,sys.argv[1:])) or list(range(n))
    L,E=error(M,B,rd('4.2'),n)
    U=envelope(M,n,L,E,sel)
    h,r,A,B=integ(U,mesh(),'.005',cr=('76','34'))
    print('real',h.str(10),r.str(10))
    assert r<rd('2e-20')

