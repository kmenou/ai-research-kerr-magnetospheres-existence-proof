"""Additional rational and ball arithmetic margins for the normalized slope theorem."""
from flint import arb as A, ctx
ctx.prec=165
def v(z):
    return A(str(z))
def verify():
    assert 7>(v(1.068)/v(1.04))**73
    assert v(2.2)/A.pi()*((39/v(.19)+1)/v(.08)).sqrt()<36
    assert v(2.2)/A.pi()*v(1.07)*19*9/(4*v(.0102))**2<80000
    for k,(n,d,lim) in enumerate(zip(
             [1.8e-27,6.51e-26,2.43e-28,1.67e-30,8.5e-28,5.81e-30,1.25e-28],
             [.015,.00135,.000098,.0000081,8.05e-7,8.05e-8,8.05e-9],
             [1e-6,.00025,.00018,.00018,.0054,.0012,.197])):
        n,d=map(v,[n,d])
        h=265*n
        j=265*(10**6*n+(1 if k==6 else 4)*10**8*h)
        m=65 if k<4 else v(42.4)*d.sqrt()+v(1.2e-7)
        err=v(3.8)*(180000*h+m*j)/d**2
        print(chr(65+k),err.str(6))
        assert err<v(lim)
    d=v(8.1e-9)
    assert v(1.07)*(v(17.2)*2/5+1100**2*4167*d/3)<36
    assert 1600+2*d**2/(v(1e-14)-d*d)*30800<2500
    h=265*(100+1590*2500)
    assert h<1060000000
    e=19*1590
    j=19*1060000000
    denom=v(3.8)*(v(1.06)*40*1060000000+2*d*d.sqrt()*j+120*d*d.sqrt()*e)+180*e*j*d**2*d.sqrt()
    print('absolute constant',denom.str(7),'relative at switch',(denom*d*d.sqrt()).str(7))
    assert denom<18*10**10 and 18*10**10*d*d.sqrt()<v(.132)
    assert 8*(1-(6*A.pi()**2-49)/18)/5>v(.69)
    # Simple exact sum bounds on the Maclaurin part with a logarithm
    for x,L,f,r,s in [(.51,.4,1.01,1.5,5),(.001,.007,.001,.005,.005)]:
        x,L,f,r,s=map(v,[x,L,f,r,s])
        c=v(.15)*x+v(.16)*L
        assert x/2+c*x/(1-x)<f
        assert c*(2-x)/(1-x)**2+v(.16)*x/(1-x)<r
        assert 2*c/(1-x)**3+v(.16)*x*(3-x)/(1-x)**2<s
    print("bounds passed")
if __name__=='__main__':verify()
