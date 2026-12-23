"""Positive Taylor coefficients for the transported problem on the spin disk."""
from constants import *

def column(v,n):
    return max(v.deriv(i) for i in J if sum(i)==n)
def table():
    q=P({Z:F('1.07'),W:F(1)})
    it=q.inv(2.20)
    lam=P({(0,0,i):F('.55')*F('1.1')**i for i in range(3)})
    o=P({(0,0,i):F('.32')*F('1.1')**i for i in range(3)})
    mu=P(.38)+o.delta()
    t=P({D:F('1.23'),(2,0,0):F('3.6')/2})
    s=P(1.02)+2*F('1.02')*t+t*t
    ih=(s*F('.157')).inv(1.2)
    S=P(2.04);iS=P(1.04)
    for k in range(2):
        L=2*(F('1.02')+t)*ih
        S.v[(k+1,0,0)]=(L*S)[k,0,0]/(k+1)
        iS.v[(k+1,0,0)]=(L*iS)[k,0,0]/(k+1)
    G=S*ih**2
    ad=F('.31')
    c=1+ad*s*o
    H=c**2*ih**2*it
    N=16*mu**2*G*it
    R=F('.5')*it*iS*c**2
    red=2*q*(F('.157')+t.inv(1.04))*ih+ad*o*it+ad**2*S*F('.5')*o**2*it
    call=P({Z:F('1.30'),E:F('1.2')})
    js=8*lam**2*(q+call)*it**2
    jr=32*lam**2*(P({Z:F('1.06'),E:F('1')}))**2*it**2
    load=8*(mu**2*it**2+lam**2)
    e=2*ad*S*o+ad**2*S*s*o**2
    for name,V in [('iS',iS),('static',R),('R0',H),('R1',N),('red',red),('js',js),('jr',jr),('load',load)]:
        print(name,*[float(column(V,k)) for k in range(3)])
    for Q,limits in [(iS,[1.041,2.55,11]),(R,[1.4,4.1,20]),(H,[4,9,38]),
                     (N,[15,51,300]),(red,[3.4,5,30]),(js,[28,134]),(jr,[53,232]),
                     (load,[8.1,25])]:
        assert all(column(Q,k)<F(str(z)) for k,z in enumerate(limits))
    for name,U in [('R0',e*ih**2*it),('B0',F('.5')*it*iS*e)]:
        peak=[max(U.deriv(i) for i in J if i[2] and sum(i)==j) for j in [1,2]]
        assert peak[0]<3 and peak[1]<6
        print(name,'slope derivatives after extracting p',*[float(j) for j in peak])
if __name__=='__main__':table()
