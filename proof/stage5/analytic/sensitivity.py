from borders import *
def jets():
    if not __debug__:raise RuntimeError("Enable assertions")
    q=P({Z:F('1.14'),W:F(1)})
    lam=P(1)
    lam.v={ (0,0,i): F('.52')*F('1.032')**i for i in range(4)}
    o=P(1)
    o.v={ (0,0,i): F('.276')*F('1.032')**i for i in range(4)}
    mu=P(.30)+o.delta()
    it=q.inv(2.07)
    # t_D=s/h, t_DD=2(1-t)s/h^3
    t=P({D:F('1.9'),(2,0,0):F('6.1')/2,(3,0,0):F('24')/6})
    s=P(1.02)+2*F('1.02')*t+t*t
    ih=(s*F('.45')).inv(1.85)
    # S=s/p, S_D=2(1-t)S/h. use recurrence.
    S=P(2.07);iS=P(1.745)
    for k in range(3):
        L=2*(F('1.02')+t)*ih
        S.v[(k+1,0,0)]=(L*S)[k,0,0]/(k+1)
        iS.v[(k+1,0,0)]=(L*iS)[k,0,0]/(k+1)
    G=S*ih**2
    G.v[Z]=F('3.6')
    c=1+F('.89')*s*o
    print('ih',vmax(ih),'s',vmax(s),'S',vmax(S),'iS',vmax(iS),'G',vmax(G))
    H=c**2*ih**2*it
    N=16*mu**2*G*it
    R=F('.5')*it*iS*c**2
    # reduced static. 2q-2+1/(2q)
    neutral=2*q+it*F('.5')
    neutral.v[Z]=F('1.75')
    neutral.v[W]=F('4.54')
    A=2*(F('.45')+t.inv(1.745))*ih
    red=q*A+F('.89')*o*it+F('.89')**2*S*F('.5')*o**2*it
    redall=red+neutral*iS
    call=P({Z:F('1.35'),E:F('1.18')})
    js=8*lam**2*(q+call)*it**2
    jr=32*lam**2*(P({Z:F('1.14'),E:F('1')}))**2*it**2
    load=8*(mu**2*it**2+lam**2)
    for name,V in [('static',R),('H',H),('N',N),('red',red),('all',redall),('js',js),('jr',jr),('load',load)]:
        print(name,vmax(V))
    # End-slope partials after extracting one factor p.
    t=F('.89')
    e=2*t*S*o+t**2*S*s*o**2
    def bound(V,c,only=False):
        for i in J:
            if (only and not i[2]) or sum(i)>=len(c): continue
            assert V.deriv(i)<F(str(c[sum(i)])),(i,V.deriv(i),c)
    bound(R,[3,17,220])
    for U in [N,H]:bound(U,[12,220,3800])
    bound(e*ih**2*it,[12,220,3800],True)
    bound(F('.5')*it*iS*e,[3,17,220],True)
    bound(js,[24,106])
    bound(jr,[49,201])
    bound(load,[6,14])
    print('Displaced state checks passed')
if __name__=='__main__':jets()
