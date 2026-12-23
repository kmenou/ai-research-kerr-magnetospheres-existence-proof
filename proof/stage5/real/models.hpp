// Quadratic model on a unit cube in seven variables, ordered
// compactified radius, angle, spin, and four secant increments.
// All operations are rounded to nearest with contraction disabled.
struct L {
    double c, v[7], q[28], e;
    L(double m=0,double x=0,double y=0,double t=0,double err=0):
        c(m),v{x,y,t,0,0,0,0},q{},e(err){}
    double lin()const{return (abs(v[0])+abs(v[1]))+(abs(v[2])+abs(v[3]))+(abs(v[4])+abs(v[5])+abs(v[6]));}
    double quad()const{
        double z=0.;for(double u:q)z+=abs(u);return z;
    }
    double rad()const{return (lin()+quad())+e;}
    double mag()const{return (1+eps)*(abs(c)+rad())+tiny;}
    double lo()const{
        double l=c-lin()-e;
        for(int i=0;i<7;i++)l+=min(q[i],0.);
        for(int i=7;i<28;i++)l-=abs(q[i]);
        return l-eps*mag()-tiny;
    }
    double hi()const{
        double h=c+lin()+e;
        for(int i=0;i<7;i++)h+=max(q[i],0.);
        for(int i=7;i<28;i++)h+=abs(q[i]);
        return h+eps*mag()+tiny;
    }
    void guard()const{if(!(e>=0&&mag()<0x1p120))throw More{0};}
};
inline L fat(L u,double d){u.e=(u.e+d)*(1+eps)+tiny;return u;}
inline L iv(double a,double b){
    if(!(b>=a))throw More{1};
    double m=(a+b)*.5;return L(m,0,0,0,(1+eps)*max(m-a,b-m)+tiny);
}
inline L op(double a){return L(a,0,0,0,eps*abs(a)+tiny);}
inline L operator-(L a){
    a.c=-a.c;
    for(auto&x:a.v)x=-x;
    for(auto&x:a.q)x=-x;
    return a;
}
inline L operator+(const L&a,const L&b){
    a.guard();b.guard();
    L z(a.c+b.c);
    for(int i=0;i<7;i++)z.v[i]=a.v[i]+b.v[i];
    for(int i=0;i<28;i++)z.q[i]=a.q[i]+b.q[i];
    z.e=(1+eps)*(a.e+b.e)+eps*z.mag()+tiny;
    return z;
}
inline L operator-(const L&a,const L&b){return a+(-b);}
static constexpr int firstQ[28]={0,1,2,3,4,5,6,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,4,4,5},secondQ[28]={0,1,2,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,3,4,5,6,4,5,6,5,6,6};
inline double crossq(const L&a,const L&b,int k){
    if(k<7)return a.v[k]*b.v[k];
    int i=firstQ[k],j=secondQ[k];return a.v[i]*b.v[j]+a.v[j]*b.v[i];
}
inline L operator*(const L&a,const L&b){
    a.guard();b.guard();
    L z(a.c*b.c);
    for(int i=0;i<7;i++)z.v[i]=a.c*b.v[i]+b.c*a.v[i];
    for(int i=0;i<28;i++)z.q[i]=a.c*b.q[i]+b.c*a.q[i]+crossq(a,b,i);
    z.e=(1+eps)*(a.e*abs(b.c)+b.e*abs(a.c)+(a.quad()+a.e)*b.rad()
                    +a.lin()*(b.quad()+b.e))+eps*a.mag()*b.mag()+tiny;
    return z;
}
inline L operator/(const L&a,const L&b){
    a.guard();b.guard();
    double d=b.lo();
    if(!(d>0x1p-140))throw More{2};
    L z(a.c/b.c);
    for(int i=0;i<7;i++)z.v[i]=(a.v[i]-b.v[i]*z.c)/b.c;
    for(int i=0;i<28;i++)z.q[i]=(a.q[i]-b.q[i]*z.c-crossq(b,z,i))/b.c;
    z.e=((1+eps)*(a.e+abs(z.c)*b.e+(b.e+b.quad())*(z.lin()+z.quad())+b.lin()*z.quad())
                   +eps*(a.mag()+z.mag()*b.mag())+tiny)/d;
    return z;
}
inline L operator*(const L&a,double b){
    a.guard();
    L z(a.c*b);
    for(int i=0;i<7;i++)z.v[i]=a.v[i]*b;
    for(int i=0;i<28;i++)z.q[i]=a.q[i]*b;
    z.e=(1+eps)*a.e*abs(b)+eps*z.mag()+tiny;return z;
}
inline L operator*(double a,const L&b){return b*a;}
inline L operator/(const L&a,double b){return a/L(b);}
inline L operator/(double a,const L&b){return L(a)/b;}
inline L sq(const L&x){return x*x;}
inline L root(const L&a){
    double l=a.lo();if(!(l>0x1p-140))throw More{3};
    double c=sqrt(a.c);
    L z(c);
    for(int i=0;i<7;i++)z.v[i]=a.v[i]/(2*c);
    for(int i=0;i<28;i++)z.q[i]=(a.q[i]-crossq(z,z,i))/(2*c);
    if(!(z.lo()>0))return iv(sqrt(l)*(1-eps),sqrt(a.hi())*(1+eps));
    return fat(z,(1+eps)*(a-z*z).mag()/(z.lo()+(1-eps)*sqrt(l)));
}

