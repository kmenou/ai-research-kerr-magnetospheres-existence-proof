"""Additional radial rows for finite real differences."""
from tables import *
import model
def newparts(M,g,c):
    u,w,t,V,W,T,B,Bw,J,ui,wi,ti=coeffs(M,g,c)
    return [u,w,ui,wi,V,W,B,Bw,J]
def check_r():
    X=modes()[1]
    v=X[retained:,:,16:18].sum(axis=0)
    print('tails of the two auxiliary rows on real radii',*(x.str(6) for x in v.max(axis=0)))
    assert all(x<rd('5e-6') for x in v.flat)
def rtable(M,j):
    v=decode(load(M,j,j+1)[0])
    model.parts=newparts
    allow=reserve()[:-2]+[rd('5e-6')]*2
    affine_table(M,v,str(work/f'D{j}.tbl'),pan=20,mesh=64,fluct=[allow]*33 if j==0 else None)
if __name__=='__main__':
    ctx.prec=350
    M,n=start()
    if sys.argv[1]=='check':check_r()
    else:
        for j in list(map(int,sys.argv[2:])) or range(retained):
            t=perf_counter()
            rtable(M,j)
            print('wrote',j,round(perf_counter()-t,2),flush=True)

