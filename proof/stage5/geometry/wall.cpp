// Rotation curvature at a conducting equator.  All radii use X=r_+/r.
#define SECOND
#include "box.hpp"
static void need(bool z){if(!z)throw logic_error("wall test");}
static L hull(L z){return iv(z.lo(),z.hi());}
struct TestWall {
    L b,d,h0,a,rp,e,p,y,Y,om;
    Data Q;
    // bracket each zero by the signs required of the exact solution.
    L testK(double X){
        L r=rp/X,R=sq(r)+sq(a),al2=(R-2*r)/sq(R);
        L s=1-sq(1-p)*iv(0,4);
        return al2*sq(1-a*s*om)/s-sq(a/R-om);
    }
    L enclosure(bool near){
        double x0=near?.74:.29,x1=near?.82:.36;
        auto f=[&](double x){return (near?1:-1)*testK(x);};
        need(f(x0).lo()>0 && f(x1).hi()<0);
        double l=x0,r=x1;
        for(int k=0;k<30;k++){
            double z=(l+r)/2;
            if(f(z).lo()>0)l=z;else r=z;
        }
        x0=l;r=x1;
        for(int k=0;k<30;k++){
            double z=(l+r)/2;
            if(f(z).hi()<0)r=z;else l=z;
        }
        need(f(x0).lo()>0&&f(r).hi()<0);
        return iv(x0,r);
    }
    pair<L,L> coeff(bool near,bool detail){
        L X=enclosure(near),v=root(root(root(X)));
        L r=rp/X,R=sq(r)+sq(a),al=root(R-2*r)/R,be=sq(a)/R;
        L chi=(r-1)/(al*R)-2*r*al;
        State f=Q.state(18,C(v),Y);
        L w=fat(1+b*(f.w+sq(X)*f.W.a),1.e-10);
        L wp=fat(-b*X*(1+b*sq(X))*al*f.Vh.a/h0,1.e-8);
        // The mean values in 1-t and in t_xi need not be attained at
        // the same label. Drop correlations completely in both.
        L wa=hull(w),wpbar=hull(wp);
        need(wa.hi()<2&&wa.lo()>0);
        L s=1-sq((1-p)*wa),h=1-be*s,omc=a/R-om,c=1-a*om*s;
        L q=w*h/s, C0=-h*wpbar/s,G=s/sq(h);
        L rel=1+G*sq((1-p)*C0);
        L V=2*chi*sq(al*c)/s+4*r*al*a/R*omc;
        L kd=-2*sq(al)*c*(2-c)*wa/(h*s);
        L A=(omc-a*sq(al)*c)*rel/sq(q),B=(V*G*C0-kd)/q;
        need((near?A:-A).lo()>0);
        if(detail)cout<<"X "<<X<<" w "<<w<<" wp "<<wp<<" A "<<A<<" B "<<B<<endl;
        return {hull(A),hull(B)};
    }
    L run(const vector<Data>&D,L t,bool onset,bool detail){
        v2=0;vt=1;
        b=89*(5+t)/(625+53*t);
        d=root(b);h0=(1+b)/2;rp=1/h0;a=d*rp;e=rp-1;
        // Root calculation uses the entire interval [p0,1].
        p=onset?L(1):L(1.-1./256,0.,1./256);
        y=root(p);Y=(32*y-29)/3;
        L w=1,prev=t;
        for(const auto& d0:D){
            Q.absorb(d0,w);
#ifdef PILOT
            w=w*(t-1);
#else
            L old=w;w=2*t*w-prev;prev=old;
#endif
        }
        need(Q.pan==19);
        if(onset)om=d/4;
        else {
            State z=Q.state(18,C(.98),Y);
            L F=1+b*z.u,I=1+b*z.i;
            L qo=fat((1+b*z.w)/(F*(2-p*F)),1e-12);
            L qi=fat((1+b*z.j)*(1/(I*(2-p*I))-b*p/(1+b)),1e-12);
            om=d*qo/(2*(qo+qi));
        }
        if(detail)cout<<"t "<<t<<" b "<<b<<" p "<<p<<" Omega "<<om<<endl;
        auto [l,s]=coeff(true,detail);
        auto [r,u]=coeff(false,detail);
        return (s-u)/((l-r)*d/2);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
#ifdef PILOT
    int k=4;
#else
    int k=12;
#endif
    vector<Data>D(k);
    for(int i=0;i<k;i++)D[i].read(string(argv[1])+to_string(i)+".tbl");
    cout<<setprecision(14);
    double l=3941./4096, low=10,top=-10;
    constexpr int J=4;
    for(int i=0;i<J;i++){
        L t(l+(2*i+1)*(1-l)/(2*J));t.v[3]=(1-l)/(2*J);
        L z=TestWall().run(D,t,false,i==0);
        cout<<"interval "<<i<<" ratio "<<z<<endl;
        low=min(low,z.lo());top=max(top,z.hi());
    }
    L t=iv(.9622771,.9622773);
    L z=TestWall().run(D,t,true,true);
    cout<<"bounds "<<low<<" "<<top<<" event "<<z<<endl;
    need(low>.18&&top<.23&&z.lo()>.19&&z.hi()<.21);
    cout<<"wall test passed"<<endl;
}

