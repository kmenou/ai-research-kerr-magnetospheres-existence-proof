"""Selected scalar inequalities in the nonlinear, parameter and angular estimates.

All decimal numbers are converted to rationals or to Arb enclosures. Each
check is performed after rounding the inputs outwards as in the paper.
"""
from flint import arb as A,ctx
ctx.prec=233
def a(x): return A(str(x))
def check(name,x,bound):
    assert x<a(bound),(name,x,bound)
    print(name,x.str(12),'<',bound)
def initial(wide):
    # Newton proof, with the exterior estimate as the last step.
    if wide:
        h,m,x,b=[a(k) for k in ('2.2e-27','3.8e-15','1.95e-11','6.1e-8')]
        n,r,s,t,c=[a(k) for k in ('9e-30','4e-18','3e-20','2e-20','3.2e-17')]
        step,eta,delta,dec=[a(k) for k in ('.003','.014','.004','.000625')]
        b1,h2,m2='5.82e-8','1.01e-32','2.2e-19'
        s3,t3,c3='1.1e-20','3.1e-17','2e-21'
        print('Long interval')
    else:
        h,m,x,b=[a(k) for k in ('1.9e-28','2.6e-16','1.4e-12','6e-9')]
        n,r,s,t,c=[a(k) for k in ('7.7e-31','2.9e-19','2e-21','2e-21','2.2e-18')]
        step,eta,delta,dec=[a(k) for k in ('.0001','.015','.003','.001')]
        b1,h2,m2='6e-9','6e-35','1.1e-21'
        s3,t3,c3='1.6e-21','7e-18','3e-22'
        print('Narrow interval')
    ah=240*n
    am=3*10**7*ah/(eta**2*eta.sqrt())+125*r
    ax=5000*m+300*s
    ab=(9*x+15000*m+25*s+85*c+t)/delta
    assert ah<h and am<m and ax<x and ab<b
    for k,v in zip(('H0','M0','X0','B0'),(ah,am,ax,ab)):print(k,v.str(13))
    check('B0 rounded',ab,b1)
    d=eta/3
    nextH=1200000000*m*h
    nextM=3*10**7*nextH/(d*d*d.sqrt())+2500000*m*m/d
    check('H1',nextH,h2);check('M1',nextM,m2)
    assert a(h2)<step*h and a(m2)<step*m
    ss=20000*m*m+400*m*x
    st=20000*m*m+400*m*b
    sc=400000*m*m
    for name,v,z in zip(('S2','Sinf','Sc'),(ss,st,sc),(s3,t3,c3)):check(name+'/ratio',v/step,z)
    assert (5000*m+300*a(s3))<x
    # Sinf has an extra 3^n, absorbed by using c_n*3^n<=1
    # in a term with an available 27^n. No such growth remains after division.
    assert (9*x+15000*m+25*a(s3)+85*a(c3)+a(t3))/delta<b
    for j,limit in [(1,'1.01'),(2,'1.03')]:
        check('weighted sum '+str(j),1+step*3**j/(1-step*3**j),limit)
    print('limiting height',((a('.079') if wide else a('.081'))-a('1.5')*(eta*9/8+delta+dec)).str(10))
    check('jet bound',16*m/(a('.37')*delta)**2/(1-9*step),'3e-8' if wide else '4e-9')
    check('outer sum',b/(1-3*step)+a('1e-24'),'6.17e-8' if wide else '6.1e-9')
def curv():
    C=a('3e5');rho=a('.0049');eta=a('.0013')
    check('multiplier for J',a('1.10')*((60*a('3.5')+800*a('2.1')+50)*113+
                    400*(12000*a('4e-15')+15*a('9e-8'))),'3e5')
    check('point multiplier',40000+180*a('2.02')/(a('.37')*eta),3000/eta)
    L=C/rho
    h0=a('8e-29');h1=a('1.3e-18');h2=a('4e-8')
    check('first energy',240*(a('8e-23')+L*h0),'1.3e-18')
    check('first angular',a('3e7')*h1/(eta**2*eta.sqrt())+
        125*(a('2.2e-11')+3000*a('4e-15')/eta/rho),'.001')
    check('second energy',240*(a('1.6e-14')+2*L*h0/rho+2*L*h1+10**4*h1),'4e-8')
    check('interpolation derivative 2',4*a(4)**-56*(80**2*56**4+600*56**2)/(1-a('1.08')/4),'1e-21')
    check('error in Pbb',2*A.pi()*a('.168')*a('6.9e-6')+a('1e-10'),'8e-6')
    check('normalized curvature',a('.168')**2*a('.0469')-2*a('.007078')/a('8.625'),'0')
    jerr=a('1.05')*(a('1.85')*(2*a('.677')+a('.007'))*a('.007')+
       a('1.38')*(a('6.01')*(2*a('.277')+a('.00143'))*a('.00143')+a('.01')*a('.0762')))
    jerr+=a('1.05')*a('1.15')*a('4e-5')*(a('3.28')**2+a('6.06'))/a('.8')**2
    check('spectral J error',jerr+a('1e-9'),'.030')
    check('spectral gap price',2*(a('6.06').sqrt()*a('.16')+a('6.06')*a('.30')/a('23.7').sqrt())**2/(1-a('6.06')/a('23.7')),'1.59')
    check('eigenvalue upper',(a('-.176')+a('.030'))/a('.081')+a('.24'),'-1.55')
    check('negative eigenvalue upper',(a('.229')+a('.030'))/a('.077')+a('.24')+a('1.59'),'5.2')
def pressure():
    k=a('1.28')*a(8).sqrt()/(2*A.pi())*(2/(a('.183')*a('.08')*a('.93')).sqrt()+
        a('1.07')*75*(2*A.pi().sqrt()).sqrt())
    check('Cauchy coefficient',k,'100')
    d=a('.017');t0=100/d.sqrt();t1=t0/d;t2=2*t1/d
    z=40*t0+t1+a('.633')*(160*t0+4*t1+max(a('9.34')*t2+600*t1+625*t0,
      a('2.02')*(a('9.34')*t2+215*t1+225*t0)))
    check('pressure coefficient',z,'9.2e7')
    h=a('1.3e-18');v=a('4e-15')
    check('tight angle',t0*h,'1e-15')
    check('angle correction',z*a('8e-29')+31000*v*v+a('9.64e-20'),'1.2e-19')
    check('static source small',a('2.2e-11')+31000*v*a('.001')+
            400*(50*a('8.12e-18')+a('1e-23')),'2.4e-11')
    check('static source all',a('2.2e-11')+31000*v*a('.001')+
            400*(50*a('12e-15')+a('1e-23')),'3e-10')
    check('p source',400*a('1e-10')+200*a('8e-11')*a('2.02')/a('.008'),'1e-5')
    def B(p,large=False,primitive=False):
        return (4 if primitive else 1)*a('1.2e-10')*p.sqrt().sqrt()+(8 if primitive else 1)*(
            a('3e-10') if large else a('2.4e-11'))*p.sqrt().sqrt().sqrt()+a('1e-5')*p
    ps=a('1e-9')
    check('outer cap response',65*B(a('1e-8'),primitive=True)+a('1e-9'),'3e-9')
    check('endpoint sensitivity small',B(ps)/(2*ps),'.0013')
    check('endpoint sensitivity large',B(a('1e-6'),large=True)/(a('.38')*a('1e-6')),'.0013')
    check('horizon slope variation',16*ps+65*B(ps,primitive=True),'1.72e-8')
    check('horizon second jet',2*(16*ps+65*B(ps))/a('.028')**2,'4.5e-5')
    for i,p in enumerate([a(2)**-42,ps]):
        x=(400*p+65*B(p)+12*(19*p+a('2e-13')*p.sqrt().sqrt().sqrt()))
        check('outer pressure derivative '+str(i),x*(4000 if not i else 2),'1.4e-6')
if __name__=='__main__':
    initial(False);initial(True);curv();pressure()
    print('All selected scalar checks passed')

