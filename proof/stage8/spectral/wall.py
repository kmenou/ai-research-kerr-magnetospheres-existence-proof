"""Min-max constants and brackets for each wall shot, using the weight oscillation."""
from flint import arb as a,ctx
ctx.prec=169
D=a(101)/100
# True angular eigenvalues relative to the explicit s^2 ones.
for j,lo,hi in [(1,'2.987','3.013'),(3,'5.399','5.450'),(5,'7.553','7.625'),(7,'9.632','9.725'),(9,'10.1','13')]:
    L=j*(j+5)
    x,y=[a('.5')+(m+a('.25')).sqrt() for m in (L/D,L*D)]
    print('degree',j,x.str(12),y.str(12))
    assert a(lo)<x<y<a(hi)
# At X<=.99 the absolute term ratio after order 4097 is below q.
q=a('.99')**2*a('1.001')
assert q<a('.982')
for L,windows in [(72,[(350,360),(660,675),(890,905)]),(90,[(315,325),(600,617),(830,842),(975,986)])]:
    for v in (1/D,D):
        lam=L*v
        for j,W in enumerate(windows):
            for i,z in enumerate(W):
                x=a(z)/1000
                b=h=x
                for m in range(1,4096,2):
                    b=b*x*x*(m*(m+5)-lam)/((m+1)*(m+2))
                    h+=b
                d=abs(b)*q/(1-q)
                assert (h if (j+i)%2==0 else -h)>d
                print('lambda',lam.str(11),'X',z,'/1000','value',(h+a(0,d)).str(12))
print('All comparison brackets passed')
