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
