// Print the matrix assembled by the archive's checker at single points (zero-width boxes).
// stdin lines: spin a Y tau2 panel j      stdout: 25 entries "re im/tau radius"
#include "quadratic.hpp"
int main(int argc,char**argv){
    if(argc<7)return 2;
    double fl=atof(argv[2]),dg=atof(argv[3]),ex=atof(argv[4]);int chart=atoi(argv[5]);
    double z,a,Y,t2,j;int panel;
    int K=chart==8?13:12;vector<Data> T(K);for(int k=0;k<K;k++)T[k].read(string(argv[1])+to_string(k)+".tbl");
    while(cin>>z>>a>>Y>>t2>>panel>>j){
        L t(z),b;
        if(chart==3)b=71*(20+7*t)/(200*(20-7*t)+71*(20+7*t));
        else if(chart==4)b=(4+t)/8;
        else if(chart==5)b=89*(5+t)/(625+53*t);
        else if(chart==6)b=(5+2*t)/(55-18*t);
        else if(chart==8){L d=op(9./160)*0+L(9)/160*(1+L(4)/7*t)/(1-L(4)/7*t);b=d*d;}
        else if(chart==10)b=21*(16+3*t)/(400+51*t);
        else if(chart==14)b=11*(5+t)/(60+10*t);
        else return 3;
        Data d;L w=1,prev=t;
        for(int k=0;k<K;k++){d.absorb(T[k],w);L old=w;w=2*t*w-prev;prev=old;}
        Params p{d,b,fl,dg,ex};
        try{auto M=p.form(L(a),L(Y),L(t2),panel,L(j));
            for(auto&r:M)for(auto&c:r)printf("%.17g %.17g %.3g ",c.a.c,c.d.c,max(c.a.rad(),c.d.rad()));puts("");
        }catch(More&m){printf("fail %d\n",m.what);}
    }
}
