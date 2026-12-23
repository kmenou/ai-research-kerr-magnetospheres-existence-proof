"""Complex radial bounds and load derivative inputs for the small-spin end."""
from dilog import Jet,numerator
from flint import arb as a,acb as c,ctx
ctx.prec=230
def box(r):return a(0,str(r))
def disk(r):return c(box(r),box(r))
def series():
    # Coefficients around X=1. Bound Cauchy tail at radius .8
    D=(6*a.pi()**2-49)/18
    q=[a(0),D]
    for k in range(79):
        q.append(((2*k*(k+1)+6)*q[-1]-(k*k-1)*q[-2]+([-4,6,-2][k] if k<3 else 0))/(k+1)**2)
    rows=[sum(abs(x)*a('.51')**k for k,x in enumerate(q[1:])),
          sum(abs(x)*a('.51')**(k-1)*k for k,x in enumerate(q[1:])),
          sum(abs(x)*a('.51')**(k-2)*k*(k-1) for k,x in enumerate(q[1:]))]
    tail=10**5*a('.8')**(-80)*a('.51')**78*80**2/(1-a('.66'))
    print('series',' '.join(x.str(7) for x in rows),'tail',tail.str(7))
    assert max(rows)+tail<a('.95')
def residual(n,small):
    b=Jet(disk('1e-14'),c(1))
    i=Jet(c((6*a.pi()**2-49)/18))
    M=(0,0)
    for j in range(1 if small else n):
        if small:
            X=Jet(disk('.001'),0,c(1))
            r=Jet(c(a('.5'))+disk('.005'));s=Jet(disk('.005'))
            f=Jet(disk('.001'),0,r.v)
        else:
            X=Jet(c(a(2*j+1,1)*a('1.003')/(2*n),box('.06')),0,c(1))
            r=Jet(disk(2));s=Jet(disk(5))
            f=Jet(disk('1.01'),0,r.v)
        for l in range(n):
            p=Jet(c(a(2*l+1,1)/(2*n)))
            g,h=numerator(b,X,p,f,r,s,i)
            M=[max(a(u),(v.abs_upper()/(1-p.v.real/2-a('1e-12'))**3).upper()) for u,v in zip(M,(g.t,h.b))]
    t=a('4.1')*((a('1.002') if small else 2)*M[0]+M[1])
    print('X small' if small else 'X all', *(a(x).str(8) for x in M),t.str(8))
    assert t<(1 if small else 1100)
if __name__=='__main__':
    import sys
    series()
    residual(64,True)
    residual(int(sys.argv[1]),False)

