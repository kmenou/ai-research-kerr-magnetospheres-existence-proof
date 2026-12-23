#define SECOND
#include "quadratic.hpp"
#include "shapes.hpp"
#include <omp.h>
struct Box {
    double a0,a1,y0,y1,t0,t1;
    int panel,j;
    double center_a()const{return (a0+a1)/2;}
    double center_y()const{return (y0+y1)/2;}
    double center_t()const{return (t0+t1)/2;}
    string desc()const{
        ostringstream s;s<<setprecision(12)<<"a "<<a0<<" "<<a1<<" y "<<y0<<" "<<y1<<" t "<<t0<<" "<<t1<<" panel "<<panel<<" j "<<j;
        return s.str();
    }
    L a()const{return L(center_a(),(a1-a0)/2,0,0);}
    L y()const{return L(center_y(),0,(y1-y0)/2,0);}
    L t()const{return L(center_t(),0,0,(t1-t0)/2);}
    pair<Box,Box> halves(int dim)const{
        Box l=*this,r=*this;
        if(dim==0)r.a0=l.a1=center_a();
        if(dim==1)r.y0=l.y1=center_y();
        if(dim==2)r.t0=l.t1=center_t();
        return {l,r};
    }
};
L ldl(array<array<C,5>,5> M,bool debug=false){
    double low=1e99;L v;
    if(debug)for(int j=0;j<5;j++)for(int i=j;i<5;i++)cerr<<j<<" "<<i<<" "<<M[j][i]<<endl;
    for(int k=0;k<5;k++){
        L d=M[k][k].a;
        if(debug)cerr<<"pivot "<<k<<" "<<d<<endl;
        if(!(d.lo()>1e-14))throw More{10+k};
        if(d.lo()<low){low=d.lo();v=d;}
        for(int i=k+1;i<5;i++)for(int j=i;j<5;j++){
            C z=conj(M[k][i])*M[k][j]/d;
            M[i][j]=M[i][j]-z;
            if(i==j)M[i][j].d=0;
        }
        if(k==2)M[3][4].d=0;
    }
    return v;
}
struct Work {
    Params p;
    int mode=-1;
    int limit=40;
    unsigned long count=0,leaves=0,splits[3]={};
    double low=1e99;
    bool corn(Box B,int k,double l,double r,int h){
        try{
            L u=iv(l,r);
            if(mode>=0){Geo{p.data,p.b,mode}.test(B.a(),B.y(),B.t(),B.panel,B.j==0?.84375:1.125,k,u);return true;}
            auto M=p.form(B.a(),B.y(),B.t(),B.panel,B.j==0?.84375:1.125,k,u);
            L v=ldl(M);low=min(low,v.lo());
            return true;
        }catch(More&m){
            if(h==9)return false;
            return corn(B,k,l,(l+r)/2,h+1)&&corn(B,k,(l+r)/2,r,h+1);
        }
    }
    int check(Box B){
        count++;
        try{
            if(B.panel==0&&B.a1<=.25){
                // At the compactified corner the direction is independent
                // of the radius. Enclose every possible ratio.
                for(int k=0;k<2;k++)
                    if(!corn(B,k,0.,1.,0))return 21;
                leaves++;
                return 0;
            }
            if(mode>=0){Geo{p.data,p.b,mode}.test(B.a(),B.y(),B.t(),B.panel,B.j==0?.84375:1.125);leaves++;return 0;}
            auto M=p.form(B.a(),B.y(),B.t(),B.panel,B.j==0?.84375:1.125);
            L v=ldl(M,p.debug);
            low=min(low,v.lo());leaves++;
            return 0;
        }catch(More& m){return m.what?m.what:20;}
    }
    int choice(Box B,int why){
        // Only an adaptive heuristic.
        double x=B.center_a();
        double T=(B.t1-B.t0)*20;
        double X=(B.a1-B.a0)*(x>.93?100:(x>.7?20:14));
        double Y=(B.y1-B.y0)*(p.data.pan==B.panel+1?.7:(p.data.pan==B.panel+2?.2:.09));
        if(x>.98)X*=2.2;
        if(mode<0&&x>.98){double k=1/(.004+1.-x); T*=.060*k; X=2.2*k*(B.a1-B.a0); Y*=.8;}
        if(why==5&&B.a1-B.a0>1./2048)return 0;
        if(x<.45)T*=.35; if(mode==0)T*=.025; if(mode==2)T=0;
        if(x<.45)Y*=.7;
        if(X>=T&&X>=Y)return 0;
        if(Y>=T)return 1;
        return 2;
    }
    bool run(Box B,int dep=0){
        int why=check(B);
        if(!why)return true;
        if(dep>=limit){
            #pragma omp critical
            cerr<<"stuck "<<why<<" "<<B.desc()<<endl;
            return false;
        }
        int i=choice(B,why);splits[i]++;
        auto [l,r]=B.halves(i);
        return run(l,dep+1)&&run(r,dep+1);
    }
};
int main(int argc,char**argv){
    if(argc<6)return 2;
    int n=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]),mode=atoi(argv[5]);
#ifdef PILOT
    if(n<1||n>30||lo < -1024 ||hi>1024 ||lo>hi ||mode< -1||mode>2)return 2;
    L t((lo+hi)/2048.); t.v[3]=(hi-lo)/2048.;
    L b=11*(5+t)/(60+10*t);
#else
    if(n!=12||lo < -1024 ||hi>1024 ||lo>hi ||mode< -1||mode>2)return 2;
    L t((lo+hi)/2048.); t.v[3]=(hi-lo)/2048.;
    L b=11*(5+t)/(60+10*t);
#endif
    Data d;L w=1,prev=t;
    for(int j=0;j<n;j++){
        Data D;D.read(string(argv[1])+to_string(j)+".tbl");d.absorb(D,w);
#ifdef PILOT
        w=w*(t-1);
#else
        L old=w; w=2*t*w-prev;prev=old;
#endif
    }
    #ifdef PILOT
    if(d.pan!=20)return 2;
#else
    if(d.pan!=20||d.s!=8)return 2;
#endif
    Params p{d,b,.028,.0025,.038};
    int ny=-1,jr=0,slots=(mode==0||mode==2?64:128);
    int amin=0,amax=d.pan*slots;
    if(argc>6)amin=atoi(argv[6])*slots;
    if(argc>7)amax=atoi(argv[7])*slots;
    if(amin<0||amax>d.pan*slots||amin>=amax)return 2;
    int limit=getenv("DEPTH")?atoi(getenv("DEPTH")):34;
    int fail=0;
    long tot=0,ok=0;double minp=500;
    double st=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic) reduction(+:tot,ok,fail) reduction(min:minp)
    for(int ia=amin;ia<amax;ia++){
        int i=ia%64; Work w{p,mode};w.limit=limit;Box B{i/64.,(i+1)/64.,-1.,1.,.046875*.046875,.078125*.078125,ny<0?ia/((mode==0||mode==2)?64:128):ny,ny<0?(ia/64)%2:jr};
        if(mode==0){B.t0=0;B.t1=1;}
        if(!w.run(B))fail++;
        if(getenv("PROGRESS")){
            #pragma omp critical
            cout<<ia<<" "<<w.leaves<<" splits "<<w.splits[0]<<" "<<w.splits[1]<<" "<<w.splits[2]<<" piv "<<w.low<<" elapsed "<<omp_get_wtime()-st<<endl;
        }
        tot+=w.count;ok+=w.leaves;minp=min(minp,w.low);
    }
    cout<<"spin "<<lo<<" "<<hi<<" mode "<<mode<<" panels "<<amin/slots<<" "<<amax/slots<<" total "<<tot<<" leaves "<<ok<<" lower "<<minp<<" time "<<omp_get_wtime()-st<<" failed "<<fail<<endl;
    return fail?1:0;
}

