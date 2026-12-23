"""An upper Darboux sum for the trace integral on both highest spin bands."""
from flint import arb as a,ctx

def check():
    if not __debug__:raise RuntimeError('assertions must be enabled')
    ctx.prec=110
    R=a(21)/20
    lo=a(1)/34
    hi=a(38)/311
    ts=[a('1e-5')*R**i for i in range(521)]
    qs=[a('1e-4')*R**i for i in range(162)]
    assert ts[-1]>10**6 and qs[-1]>a('.25')
    intervals=[]
    for t,u in zip(ts,ts[1:]):
        low=t/(2+2*(hi**2+u*u).sqrt()+u*u)
        high=(u*u+(hi*a('.079'))**2).sqrt()/(a('.987')*(2+2*t+t*t))
        intervals.append(((u-t)/(t*t+lo**2).sqrt(),low,high))
    tail=a('.0002')+a('.0102')
    f=lambda t:t/(1+t*t)
    bound=a(0)
    for q,Q in zip(qs,qs[1:]):
        S=tail
        for w,x,z in intervals:
            S+=w*f(a(1).max(x/Q)).min(f(a(1).min(z/q)))
        assert S<a('3.47')
        bound=bound.max(S)
    print('Trace mass check passed for 161 label and 520 radial intervals')
    print('Maximum upper sum',bound.str(17))
    print('Two curves, coefficient of y',(8*a('.972')*bound).str(17))

if __name__=='__main__':check()

