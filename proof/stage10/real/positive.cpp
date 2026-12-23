#include "real.hpp"
#include <omp.h>
struct Box{
 double l,r,s,t;int panel;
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
        auto M=B.form(box.x(),box.y(),box.panel,chart,arg);
        for(int i=0;i<5;i++){
            L d=M[i][i]-op(margin);
            if(B.debug)cerr<<"piv "<<i<<" "<<d<<endl;
            if(!(d.lo()>1.e-10)){fail=i+10;return false;}
            low=min(low,d.lo());
            for(int k=i+1;k<5;k++)for(int j=k;j<5;j++)M[k][j]=M[k][j]-M[i][k]*M[i][j]/d;
        }
        count++;return true;
    }catch(More&e){fail=e.what;return false;}
 }
 bool corner(const Box&box,int chart,double l,double r,int k){
    if(one(box,chart,iv(l,r)))return true;
    if(k==0)return false;
    double z=(l+r)*.5;
    return corner(box,chart,l,z,k-1)&&corner(box,chart,z,r,k-1);
 }
 bool run(const Box&box,int dep=0){
    if(box.panel==0&&(box.r<=.25||box.l>=.9990)){
        if(corner(box,0,0,1,9)&&corner(box,1,0,1,9))return true;
    }else if(one(box))return true;
    if(dep>=limit){
        #pragma omp critical
        cerr<<"stuck "<<fail<<" at "<<setprecision(14)<<box.x()<<" "<<box.panel<<" "<<box.y()<<endl;
        return false;
    }
    Box lo=box,hi=box;
    double XX=(box.r-box.l)*(box.l>.95?64:24);
    double ym=ldexp(1.,box.panel-17);
    if(box.l>.91) XX=max(XX, (box.r-box.l)*.28/(1-box.l+ym*.055));
    if(box.r<.45) XX=max(XX, (box.r-box.l)*7/(.05+box.r));
    double YY=(box.t-box.s)*(box.panel>=17?1:(box.panel==16?.3:.06));
    if((XX>YY||box.panel==0)&&box.r-box.l>0x1p-30)lo.r=hi.l=(box.l+box.r)/2;
    else lo.t=hi.s=(box.s+box.t)/2;
    return run(lo,dep+1)&&run(hi,dep+1);
 }
};
double num(string s,double q){const char* f=getenv(s.c_str());return f?atof(f):q;}
int main(int argc,char**argv){
 if(argc<3)return 2;
 int lo=atoi(argv[1]),hi=atoi(argv[2]);
 if(lo < -1024 ||hi>1024 ||lo>hi)return 2;
 L t((lo+hi)/2048.,0,0,(hi-lo)/2048.);
#ifdef PILOT
 L b=21*(16+3*t)/(400+51*t);
 int J=1;
#else
 L b=21*(16+3*t)/(400+51*t);
 int J=12;
#endif
 string dir=getenv("OUTPUT")?getenv("OUTPUT"):"../../tmp10/cert";
 Data P,T;L w=1, prev=t;
 for(int j=0;j<J;j++){
    Data D;D.read(dir+"/G"+to_string(j)+".tbl");P.absorb(D,w);
    Data H;H.read(dir+"/D"+to_string(j)+".tbl");T.absorb(H,w);
#ifdef PILOT
    w=w*(t-1);
#else
    L old=w;w=2*t*w-prev;prev=old;
#endif
 }
 #ifdef PILOT
 if(P.pan!=19||T.pan!=19)return 2;
#else
 if(P.s!=8||T.s!=8||P.pan!=20||T.pan!=20)return 2;
#endif
 Real A{P,T,b};
 A.delta=num("DELT",.0001);A.du=num("DELD",-1.);A.de=num("DELE",-1.);
 A.j=num("MULT",1.25);A.loss=num("LOSS",1.);
 if(argc>3&&string(argv[3])=="point"){
    A.debug=num("DEBUG",0);
    double x,y;
    while(cin>>x>>y){
        #ifdef PILOT
        int i=y>.8125?18:y>.5?17:max(0,int(ceil(log2(y)))+P.pan-2);
        double Y=i==18?(32*y-29)/3:i==17?(32*y-21)/5:y/ldexp(1.,i+2-P.pan)*(i==0?2:4)-(i==0?1:3);
        #else
        int i=y>.875?19:y>.6875?18:y>.5?17:max(0,int(ceil(log2(y)))+17);
        double Y=i==19?(32*y-30)/2:i==18?(32*y-25)/3:i==17?(32*y-19)/3:y/ldexp(1.,i-17)*(i==0?2:4)-(i==0?1:3);
        #endif
        try{
            auto M=A.form(x,Y,i);
            for(int i=0;i<5;i++)for(int k=0;k<5;k++)cout<<setprecision(16)<<M[i][k].c<<" "<<M[i][k].rad()<<" ";
            cout<<endl;
        }catch(More&e){cerr<<"failed "<<e.what<<endl;return 1;}
    }return 0;
 }
 int first=argc>3?atoi(argv[3]):0,last=argc>4?atoi(argv[4]):P.pan;
 int left=argc>5?atoi(argv[5]):0,right=argc>6?atoi(argv[6]):64;
 int fail=0;
 double time=omp_get_wtime();
 long accepted=0,tot=0;
 double low=1e9;
 #pragma omp parallel for schedule(dynamic) reduction(+:fail,accepted,tot) reduction(min:low)
 for(int i=first*64;i<last*64;i++){
    Work w{A};w.limit=int(num("DEPTH",34));w.margin=num("BOUND",0.);
    int k=i%64;if(k<left||k>=right)continue;
    bool ok=w.run({k/64.,(k+1)/64.,-1.,1.,i/64});
    if(!ok)fail++;
    low=min(low,w.low);accepted+=w.count;tot+=w.tot;
    #pragma omp critical
    if(getenv("PROGRESS"))cout<<i<<" "<<ok<<" leaves "<<w.count<<" total "<<w.tot<<" pivot "<<w.low<<" elapsed "<<omp_get_wtime()-time<<endl;
 }
 cout<<"total "<<tot<<" accepted "<<accepted<<" low "<<low<<" failed "<<fail<<" time "<<omp_get_wtime()-time<<endl;
 return fail?1:0;
}
