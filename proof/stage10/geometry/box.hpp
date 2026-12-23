#define REALSECANT
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <limits>
#include <cfenv>
#include <sstream>
#include <cfloat>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <iomanip>
#include <numeric>
#include <chrono>
using namespace std;
static_assert(FLT_EVAL_METHOD==0 && numeric_limits<double>::is_iec559
    && numeric_limits<double>::digits==53 && numeric_limits<double>::max_exponent==1024);
#ifdef __FAST_MATH__
#error "requires round-to-nearest binary64 with no reassociation"
#endif
struct More{int what;};
const double eps=0x1p-42, tiny=0x1p-800;
#ifdef SECOND
#include "jets.hpp"
#else
struct L {
    double c,r,s,t,e;
    L(double m=0,double a=0,double b=0,double d=0,double x=0):c(m),r(a),s(b),t(d),e(x){}
#ifdef REALSECANT
    double u[1]={};
    double lin()const{return abs(r)+abs(s)+abs(t)+abs(u[0]);}
#else
    double lin()const{return (abs(r)+abs(s))+abs(t);}
#endif
    double rad()const{return lin()+e;}
    double mag()const{return (1+eps)*(abs(c)+rad())+tiny;}
    double lo()const{return c-rad()-eps*mag()-tiny;}
    double hi()const{return c+rad()+eps*mag()+tiny;}
    void guard()const{if(!(e>=0&&mag()<0x1p120))throw More{0};}
};
inline L fat(L u,double d){u.e=(u.e+d)*(1+eps)+tiny;return u;}
inline L iv(double a,double b){
    if(!(b>=a))throw More{1};
    double m=(a+b)*.5;return L(m,0,0,0,(1+eps)*max(m-a,b-m)+tiny);
}
inline L op(double a){return L(a,0,0,0,eps*abs(a)+tiny);}
inline L operator-(L a){
    a.c=-a.c;a.r=-a.r;a.s=-a.s;a.t=-a.t;
#ifdef REALSECANT
    for(double &c:a.u)c=-c;
#endif
    return a;
}
inline L operator+(L a,L b){
    a.guard();b.guard();
    L z(a.c+b.c,a.r+b.r,a.s+b.s,a.t+b.t);
#ifdef REALSECANT
    for(int i=0;i<1;i++)z.u[i]=a.u[i]+b.u[i];
#endif
    z.e=(1+eps)*(a.e+b.e)+eps*z.mag()+tiny;return z;
}
inline L operator-(L a,L b){return a+(-b);}
inline L operator*(L a,L b){
    a.guard();b.guard();
    L z(a.c*b.c,a.c*b.r+b.c*a.r,a.c*b.s+b.c*a.s,a.c*b.t+b.c*a.t);
#ifdef REALSECANT
    for(int i=0;i<1;i++)z.u[i]=a.c*b.u[i]+b.c*a.u[i];
#endif
    z.e=(1+eps)*(a.e*abs(b.c)+b.e*abs(a.c)+a.rad()*b.rad())+eps*a.mag()*b.mag()+tiny;
    return z;
}
inline L operator/(L a,L b){
    a.guard();b.guard();
    double d=b.lo();
    if(!(d>0x1p-140))throw More{2};
    L z(a.c/b.c);z.r=(a.r-b.r*z.c)/b.c;z.s=(a.s-b.s*z.c)/b.c;z.t=(a.t-b.t*z.c)/b.c;
#ifdef REALSECANT
    for(int i=0;i<1;i++)z.u[i]=(a.u[i]-b.u[i]*z.c)/b.c;
#endif
    z.e=((1+eps)*(a.e+abs(z.c)*b.e+b.rad()*z.lin())+eps*(a.mag()+z.mag()*b.mag())+tiny)/d;return z;
}
inline L operator*(L a,double b){return a*L(b);}
inline L operator*(double a,L b){return L(a)*b;}
inline L operator/(L a,double b){return a/L(b);}
inline L operator/(double a,L b){return L(a)/b;}
inline L sq(L x){return x*x;}
inline L root(L a){
    double l=a.lo();if(!(l>0x1p-140))throw More{3};
    double c=sqrt(a.c);
    L z(c,a.r/(2*c),a.s/(2*c),a.t/(2*c));
#ifdef REALSECANT
    for(int i=0;i<1;i++)z.u[i]=a.u[i]/(2*c);
#endif
    if(!(z.lo()>0))return iv(sqrt(l)*(1-eps),sqrt(a.hi())*(1+eps));
    return fat(z,(1+eps)*(a-z*z).mag()/(z.lo()+(1-eps)*sqrt(l)));
}
#endif
inline L tight(L z,double lo,double hi){
    double l=max(lo,z.lo()),r=min(hi,z.hi());
    if(l>r)throw logic_error("empty");
    return .6*(r-l)<z.e?iv(l,r):z;
}
inline ostream& operator<<(ostream& s,L a){
    return s<<"["<<a.lo()<<","<<a.hi()<<"]";
}
// Complex numbers a+i*tau*d, affine in (x,y,tau^2).
inline thread_local L v2,vt;
struct C{
    L a,d;
    C(L a0=0,L d0=0):a(a0),d(d0){}
    C(double a0):a(a0),d(0){}
    double mag()const{return (1+eps)*sqrt(a.mag()*a.mag()+v2.mag()*d.mag()*d.mag())+0x1p-480;}
};
inline C operator-(C a){return C(-a.a,-a.d);}
inline C operator+(C a,C b){return C(a.a+b.a,a.d+b.d);}
inline C operator-(C a,C b){return a+(-b);}
inline C operator*(C a,C b){return C(a.a*b.a-v2*a.d*b.d,a.a*b.d+b.a*a.d);}
inline C operator*(C a,L b){return C(a.a*b,a.d*b);}
inline C operator*(L a,C b){return b*a;}
inline C operator*(C a,double b){return C(a.a*b,a.d*b);}
inline C operator*(double a,C b){return b*a;}
inline C operator/(C a,L b){return C(a.a/b,a.d/b);}
inline C operator/(C a,double b){return a/L(b);}
inline C conj(C a){return C(a.a,-a.d);}
inline C sq(C a){return a*a;}
inline L norm(C a){return sq(a.a)+v2*sq(a.d);}
inline C operator/(C a,C b){return a*conj(b)/norm(b);}
inline C root(C a){L q=root((a.a+root(norm(a)))*.5);return C(q,a.d/(2*q));}
inline C expm(L h,bool div=false){
    // e^(i tau h) or (e^(i tau h)-1)/(i tau h)
    if(vt.mag()*h.mag()>.6)throw More{4};
    C z(1);
    for(int k=18;k>=1;k--){
        z=C(1)+C(0,h)*z/(k+int(div));
    }
    return C(fat(z.a,1e-18),fat(z.d,4e-17));
}
inline C err(C a,double r){return C(fat(a.a,r),fat(a.d,(1+eps)*r/vt.lo()));}
inline ostream& operator<<(ostream& s,C a){return s<<a.a<<" + iT "<<a.d;}
struct Poly{
    double rem;vector<vector<double>> t;
    vector<vector<L>> wt;
    double acc=0;
    void absorb(const Poly&f,L val){
        acc=(1+eps)*(acc+f.rem*val.mag())+tiny;
        if(wt.size()<f.t.size())wt.resize(f.t.size());
        for(size_t i=0;i<f.t.size();i++){
            if(wt[i].size()<f.t[i].size())wt[i].resize(f.t[i].size());
            for(size_t j=0;j<f.t[i].size();j++)wt[i][j]=wt[i][j]+val*f.t[i][j];
        }
        rem=acc;
    }
    void read(istream& is){
        int n;
        auto rd=[&](){long long u;if(!(is>>u)||abs(u)>=(1LL<<52))throw logic_error("table");return u*0x1p-43;};
        rem=rd();if(!(is>>n)||n<1||n>16||rem<0)throw logic_error("shape");t.resize(n);
        for(auto&r:t){int m;if(!(is>>m)||m<0||m>24)throw logic_error("length");r.resize(m);for(auto&v:r)v=rd();}
    }
    C operator()(C v,L y)const{
        C val;
        for(int i=int(wt.size())-1;i>=0;i--){
            const auto&r=wt[i];C z;
            for(int j=int(r.size())-1;j>=0;j--)z=z*v+C(r[j]);
            val=val*y+z;
        }
        return err(val,rem);
    }
};
struct State{
    L u,w,i,j;
    C V,W,B,Vh,Wh;
};
struct Data{
    int mesh,pan,s;
    void absorb(const Data&f,L v){
        if(pol.empty()){mesh=f.mesh;pan=f.pan;s=f.s;pol.resize(pan);}
        if(mesh!=f.mesh||pan!=f.pan||s!=f.s)throw logic_error("grid");
        for(int i=0;i<pan;i++)for(int j=0;j<9;j++){
            auto& p=pol[i][j];const auto& a=f.pol[i][j];
            if(p.empty())p.resize(a.size());
            if(p.size()!=a.size())throw logic_error("count");
            for(size_t k=0;k<p.size();k++)p[k].absorb(a[k],v);
        }
    }
    vector<array<vector<Poly>,9>> pol;
    void read(const string& path){
        if(fegetround()!=FE_TONEAREST)throw logic_error("rounding");ifstream f(path);if(!(f>>pan>>mesh>>s))throw logic_error("file");
        pol.resize(pan);
        for(auto& a:pol)for(int k=0;k<9;k++){
            a[k].resize(k<4?1:mesh+1);
            for(auto& q:a[k])q.read(f);
        }
        if((s!=8&&s!=16)||mesh!=32||pan<8||pan>31)throw logic_error("unsupported grid");
    }
    State state(int iy,C v,L y)const{
        const auto& A=pol.at(iy);
        int iv=clamp((int)nearbyint(v.a.c*mesh),0,mesh);
        C w=mesh*v-C((double)iv);
        if(!(w.mag()<1))throw More{5};
        C z[9];
        for(int k=0;k<9;k++)z[k]=A[k][k<4?0:iv](w,y);
        return {z[0].a,z[1].a,z[2].a,z[3].a,z[4],z[5],z[6],z[7],z[8]};
    }
};

