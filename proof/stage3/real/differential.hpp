#pragma once
#define REALSECANT
#include "realbox.hpp"
// Dual numbers a + d e, e^2=0, for the real radial derivative and multiplier.
struct D {
    L a,d;
    D(L a0=0,L d0=0):a(a0),d(d0){}
    D(double v):a(v),d(0){}
};
inline D operator-(D f){return D(-f.a,-f.d);}
inline D operator+(D f,D g){return D(f.a+g.a,f.d+g.d);}
inline D operator-(D f,D g){return f+(-g);}
inline D operator*(D f,D g){return D(f.a*g.a,f.d*g.a+f.a*g.d);}
inline D operator/(D f,D g){L h=f.a/g.a;return D(h,(f.d-h*g.d)/g.a);}
inline D sq(D f){return f*f;}
inline D inv(D f){return D(1.)/f;}
// overloads for L and nonintegers
inline D operator+(D f,L g){return D(f.a+g,f.d);}
inline D operator+(L g,D f){return f+g;}
inline D operator-(D f,L g){return D(f.a-g,f.d);}
inline D operator-(L g,D f){return -f+g;}
inline D operator*(D f,L g){return D(f.a*g,f.d*g);}
inline D operator*(L g,D f){return f*g;}
inline D operator/(D f,L g){return D(f.a/g,f.d/g);}
inline D operator/(L g,D f){return D(g)/f;}
inline D operator+(D f,double g){return f+L(g);}
inline D operator+(double g,D f){return f+g;}
inline D operator-(D f,double g){return f-L(g);}
inline D operator-(double g,D f){return -f+g;}
inline D operator*(D f,double g){return f*L(g);}
inline D operator*(double g,D f){return f*g;}
inline D operator/(D f,double g){return f/L(g);}
inline D operator/(double g,D f){return L(g)/f;}
inline ostream& operator<<(ostream& s,D x){return s<<x.a<<" / "<<x.d;}
struct Lin {
    D v[5];
    int mask=0;
    Lin(){}
    Lin(int i,D a){v[i]=a;mask=1<<i;}
};
struct Quad {
    D a[5][5];
    int mask=0;
};
inline Lin operator+(const Lin&f,const Lin&g){
    Lin z;z.mask=f.mask|g.mask;
    for(int i=0;i<5;i++)if(z.mask>>i&1)z.v[i]=f.v[i]+g.v[i];
    return z;
}
inline Lin operator*(D h,const Lin&f){
    Lin v;v.mask=f.mask;
    for(int i=0;i<5;i++)if(f.mask>>i&1)v.v[i]=h*f.v[i];
    return v;
}
inline Lin operator-(const Lin&f){return D(-1.)*f;}
inline Lin operator-(const Lin&f,const Lin&g){return f+(-g);}
inline Quad operator+(const Quad&f,const Quad&g){
    Quad z;z.mask=f.mask|g.mask;
    for(int i=0;i<5;i++)if(z.mask>>i&1)for(int j=i;j<5;j++)if(z.mask>>j&1)z.a[i][j]=f.a[i][j]+g.a[i][j];
    return z;
}
inline Quad operator*(D h,const Quad&f){
    Quad z;z.mask=f.mask;
    for(int i=0;i<5;i++)if(z.mask>>i&1)for(int j=i;j<5;j++)if(z.mask>>j&1)z.a[i][j]=h*f.a[i][j];
    return z;
}
inline Quad operator-(const Quad&f){return D(-1.)*f;}
inline Quad operator-(const Quad&f,const Quad&g){return f+(-g);}
inline Quad operator*(const Lin&f,const Lin&g){
    Quad z;
    if(!f.mask||!g.mask)return z;
    z.mask=f.mask|g.mask;
    for(int i=0;i<5;i++)if(z.mask>>i&1)for(int j=i;j<5;j++)if(z.mask>>j&1)
        z.a[i][j]=i==j?f.v[i]*g.v[i]:(f.v[i]*g.v[j]+f.v[j]*g.v[i])*.5;
    return z;
}
inline Quad sq(const Lin&f){return f*f;}
// Jet through second order, with the 1/2 in the quadratic coefficient.
struct Jet{
    D a;Lin v;Quad q;
    Jet(D c,const Lin&u=Lin(),const Quad&Q=Quad()):a(c),v(u),q(Q){}
    Jet scaled(D m)const{return Jet(a,m*v,sq(m)*q);}
};
inline Jet operator+(const Jet&f,const Jet&g){return Jet(f.a+g.a,f.v+g.v,f.q+g.q);}
inline Jet operator-(const Jet&f,const Jet&g){return Jet(f.a-g.a,f.v-g.v,f.q-g.q);}
inline Jet operator*(const Jet&f,const Jet&g){return Jet(f.a*g.a,f.a*g.v+g.a*f.v,f.a*g.q+g.a*f.q+f.v*g.v);}
inline Jet operator*(D d,const Jet&f){return Jet(d*f.a,d*f.v,d*f.q);}
inline Jet sq(const Jet&f){return f*f;}
inline Jet inv(const Jet&f){
    D r=inv(f.a);
    return Jet(r,(-sq(r))*f.v,sq(r)*(r*sq(f.v)-f.q));
}
inline Jet operator/(const Jet&f,const Jet&g){return f*inv(g);}

inline L operator+(L f,double g){return f+L(g);}
inline L operator+(double f,L g){return L(f)+g;}
inline L operator-(L f,double g){return f-L(g);}
inline L operator-(double f,L g){return L(f)-g;}

// At the end of the jet calculation integrate the four correlated
// linear parts in s over 1, ds, 2(1-s) ds or evaluate them at 0.
inline L avg(L x,int div){
    for(int i=3;i<7;i++)x.v[i]=div?x.v[i]/div:0;
    for(int i=0;i<28;i++){
        int k=(firstQ[i]>=3)+(secondQ[i]>=3);
        if(k)x.q[i]=div?x.q[i]/(k==1?div:(div==2?3:6)):0;
    }
    return fat(x,eps*x.rad());
}
inline L symb(double rad,int k){
    L x; x.v[k+3]=rad;
    return fat(x,eps*rad);
}
inline D avg(D x,int div){return D(avg(x.a,div),avg(x.d,div));}
inline Lin avg(Lin x){for(D&d:x.v)d=avg(d,2);return x;}
inline Quad avg(Quad x){for(auto&r:x.a)for(D&d:r)d=avg(d,3);return x;}
