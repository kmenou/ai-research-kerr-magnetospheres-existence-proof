#define REAL_SMALL
#include "real.hpp"
#include <omp.h>
struct Box{
 double l,r,s,t;int panel; double d0=0.,d1=1./64;
 L x()const{return L((l+r)/2,(r-l)/2);}
 L y()const{return L((s+t)/2,0,(t-s)/2);}
};
struct Work{
 Real B;
 int limit=34;
 double low=1e9;
 long count=0,tot=0;
 int fail=0;
 double margin=0;
 bool one(const Box&box,int chart=-1,L arg=0){
    tot++;
    try{
        B.d=(chart>=0?iv(box.d0,box.d1):L((box.d0+box.d1)/2,0,0,(box.d1-box.d0)/2)); B.b=sq(B.d);
        auto M=B.form(box.x(),box.y(),box.panel,chart,arg);
        for(int i=0;i<7;i++){
            L d=M[i][i]-op(margin);
            if(B.debug)cerr<<"piv "<<i<<" "<<d<<endl;
            if(!(d.lo()>1.e-10)){fail=i+10;return false;}
            low=min(low,d.lo());
            for(int k=i+1;k<7;k++)for(int j=k;j<7;j++)M[k][j]=M[k][j]-M[i][k]*M[i][j]/d;
        }
        count++;return true;
    }catch(More&e){fail=e.what;return false;}
 }
 bool corner(const Box&box,int chart,double l,double r,int k){
    if(one(box,chart,L((l+r)/2,0.,0.,(r-l)/2)))return true;
    if(k==0)return false;
    double z=(l+r)*.5;
    return corner(box,chart,l,z,k-1)&&corner(box,chart,z,r,k-1);
 }
 bool run(const Box&box,int dep=0){
    #ifdef REAL_SMALL
    bool end=(box.r<=1./256||box.l>=255./256);
    if(end)
#else
    if(box.panel==0&&(box.r<=.25||box.l>=.999992))
#endif
    {
        if(corner(box,0,0,1,7)&&corner(box,1,0,1,7))return true;
    }else if(one(box))return true;
    if(dep>=limit){
        #pragma omp critical
        cerr<<"stuck "<<fail<<" at "<<setprecision(14)<<box.x()<<" "<<box.panel<<" "<<box.y()<<" d "<<box.d0<<" "<<box.d1<<endl;
        return false;
    }
    Box lo=box,hi=box;
#ifdef REAL_SMALL
    double XX=(box.r-box.l)*(end?5:5+1/(.002+min(box.l,1-box.r)));
    double YY=box.t-box.s;
    double DD=(box.d1-box.d0)*(end?.5:(.6/(.002+min(box.l,1-box.r))));
    if(XX>YY&&XX>DD)lo.r=hi.l=(box.l+box.r)/2;
    else if(DD>YY)lo.d1=hi.d0=(box.d0+box.d1)/2;
#else
    double XX=(box.r-box.l)*(box.l>.95?64:24);
    double ym=ldexp(1.,box.panel-17);
    if(box.l>.91) XX=max(XX, (box.r-box.l)*.28/(1-box.l+ym*.055));
    if(box.r<.45) XX=max(XX, (box.r-box.l)*7/(.05+box.r));
    double YY=(box.t-box.s)*(box.panel==17?1:(box.panel==16?.3:.06));
    if((XX>YY||box.panel==0)&&box.r-box.l>0x1p-30)lo.r=hi.l=(box.l+box.r)/2;
#endif
    else lo.t=hi.s=(box.s+box.t)/2;
    return run(lo,dep+1)&&run(hi,dep+1);
 }
};
double num(string s,double q){const char* f=getenv(s.c_str());return f?atof(f):q;}

int main(int argc,char**argv){
 if(argc<3)return 2;
 int lo=atoi(argv[1]),hi=atoi(argv[2]);
 if(lo<0||hi>256||lo>hi)return 2;
 Data P,T;
 L d=iv(0.,1./64);
 Real A{P,T,sq(d),d};
 A.delta=num("DELT",.025);
 A.j=num("MULT",1.5);
 Work w{A};
 w.limit=int(num("DEPTH",24));w.margin=num("BOUND",.0001220703125);
 double tic=omp_get_wtime();
 for(int k=lo;k<hi;k++){
    bool ok=w.run({k/256.,(k+1)/256.,0.,1.,0});
    cout<<k<<" "<<ok<<" leaves "<<w.count<<" total "<<w.tot<<" pivot "<<w.low<<" elapsed "<<omp_get_wtime()-tic<<endl;
    if(!ok)return 1;
 }
 return 0;
}
