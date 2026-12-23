#define SECOND
#include "quadratic.hpp"
#include "shapes.hpp"
#include <omp.h>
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
    int j,ratio,limit,mode;
    const Data& data;
    long count=0,leaves=0;
    double low=100.;
    int test(array<double,4> q,array<double,4> h,bool debug=false){
        L x(q[0],h[0]),y(q[1],0,h[1]),t(q[2],0,0,h[2]),u(q[3]);u.v[3]=h[3];
        L d=ratio<0?u:iv(0,1./64),jc=j?2.25:1.25;
        try{
            if(mode>=0){
                Geo{data,d,mode}.test(x,y,t,0,jc,ratio,u);
                return 0;
            }
            Params p{data,d,.08,.005,.065,debug};
            auto M=p.form(x,y,t,0,jc,ratio,u);
            L w=ldl(M,debug);low=min(low,w.lo());
        }catch(More m){return m.what?m.what:20;}
        return 0;
    }
    bool run(array<double,4> q,array<double,4> h,int depth=0){
        count++;
        int k=test(q,h);
        if(!k){leaves++;return true;}
        if(depth>=limit){
            #pragma omp critical
            {
                cerr<<setprecision(10)<<"stuck "<<k<<" j "<<j<<" ratio "<<ratio<<" depth "<<depth<<" q";
                for(double v:q)cerr<<" "<<v;
                cerr<<" h";for(double v:h)cerr<<" "<<v;
                cerr<<" point "<<test(q,{0.,0.,0.,0.},getenv("DEBUG"))<<endl;
            }
            return false;
        }
        double x=q[0];
        double ax=h[0]*max((ratio<0?1./x:8.),max(6.,1./(1.02-x)));
        double ay=h[1]*(q[1]<.7?1:3),at=h[2]*(mode==0?.10:55),au=h[3]*(ratio<0?min(200.,.76/min(x,1.004-x)):3);
        if(ratio<0)au=h[3]*max(6.,min(200.,.76/min(x,1.004-x)));
        int i=ax>=max(ay,max(at,au))?0:ay>=max(at,au)?1:at>=au?2:3;
        h[i]*=.5;
        q[i]-=h[i];if(!run(q,h,depth+1))return false;
        q[i]+=2*h[i];return run(q,h,depth+1);
    }
};
int main(int argc,char**argv){
    if(argc<4)return 2;
    Data data;
    int mode=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    int limit=getenv("DEPTH")?atoi(getenv("DEPTH")):36;
    if(lo<0||hi>512||lo>=hi||mode< -1||mode>2)return 2;
    long tot=0,leaf=0;int fail=0;double low=100.;
    double t0=omp_get_wtime();
    #pragma omp parallel for schedule(dynamic) reduction(+:tot,leaf,fail) reduction(min:low)
    for(int a=lo;a<hi;a++){
        int i=a%256;
        for(int k=i?-1:0;k<=(i?-1:4);k++){
            int r=k<=1?k:-1;
            double x=i?(i+.5)/256:r<0?ldexp(1.5,-13+k):1./4096;
            double h=i?1./512:r<0?x/3:x;
            double t=.046875*.046875,b=.0859375*.0859375;
            if(mode==2)b=t=0.;if(mode==0){b=1.;t=0.;}
            double s=r<0?1./128:.5;
            Work w{a/256,r,limit,mode,data};
            if(!w.run({x,.5,(b+t)/2,s},{h,.5,(b-t)/2,s}))fail++;
            tot+=w.count;leaf+=w.leaves;low=min(low,w.low);
            if(getenv("PROGRESS")){
                #pragma omp critical
                cout<<a<<" k "<<k<<" r "<<r<<" "<<w.leaves<<" "<<w.low<<" "<<omp_get_wtime()-t0<<endl;
            }
        }
    }
    cout<<mode<<" "<<lo<<" "<<hi<<" total "<<tot<<" leaves "<<leaf<<" min "<<low<<" time "<<omp_get_wtime()-t0<<" failed "<<fail<<endl;
    return fail?1:0;
}

