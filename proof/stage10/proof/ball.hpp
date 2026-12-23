// Fixed-point interval arithmetic for the tensor polynomial certificate.
// Compile without fast-math. Requires little-endian 64-bit GMP limbs.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <bit>
#include <limits>
#include <vector>
#include <gmp.h>
using namespace std;
using W=mp_limb_t;
static_assert(sizeof(W)==8 && GMP_NUMB_BITS==64);
static_assert(std::endian::native==std::endian::little);
static_assert(numeric_limits<double>::is_iec559);
#ifdef __FAST_MATH__
#error This verifier requires IEEE arithmetic
#endif
#ifdef NDEBUG
#error This verifier requires assertions
#endif
static constexpr double grow=1+0x1p-44, unit=0x1p-320;
static constexpr double sc[7]={unit,0x1p-256,0x1p-192,0x1p-128,0x1p-64,1.,0x1p64};
// Signed 448-bit center in units 2^-320. Nonnegative radius r, same units.
struct Ball {
    W w[7];
    double r;
    static Ball zero(){return Ball{};}
    static Ball integer(int i){
        Ball z={};
        z.w[5]=(W)(int64_t)i;
        z.w[6]=(i<0?~W(0):W(0));
        return z;
    }
    W sign()const{return w[6]>>63;}
    bool iszero()const{return !r&&!(w[0]|w[1]|w[2]|w[3]|w[4]|w[5]|w[6]);}
    double mag() const {
        W mask=-sign();
        int k=6;
        while(k>0&&w[k]==mask)k--;
        double t=k?((double)(w[k-1]^mask)+1.)*0x1p-64:1.; return ((double)(w[k]^mask)+t)*(grow*sc[k]);
    }
    double upper() const {
        auto v=(mag()+unit*r)*grow;
        assert(isfinite(v));
        return v;
    }
    Ball operator+(const Ball &b) const {
        Ball z;
        mpn_add_n(z.w,w,b.w,7);
        assert(sign()!=b.sign()||z.sign()==sign());
        z.r=(r+b.r)*grow;
        return z;
    }
    Ball operator-(const Ball &b) const {
        Ball z;
        mpn_sub_n(z.w,w,b.w,7);
        assert(sign()==b.sign()||z.sign()==sign());
        z.r=(r+b.r)*grow;
        return z;
    }
    Ball operator-()const{
        Ball z;
        mpn_neg(z.w,w,7);
        assert(!sign()||!z.sign());
        z.r=r;
        return z;
    }
    Ball operator*(const Ball&b)const{
        W d[14];mpn_mul_n(d,w,b.w,7);
        if(sign())mpn_sub_n(d+7,d+7,b.w,7);
        if(b.sign())mpn_sub_n(d+7,d+7,w,7);
        Ball z;
        memcpy(z.w,d+5,sizeof(w));
        assert(d[12]==-z.sign()&&d[13]==d[12]);
        z.r=(1.+r*b.mag()+b.r*mag()+(unit*r)*b.r)*grow;
        return z;
    }
    Ball half()const{
        if(iszero())return Ball{};
        Ball z;
        mpn_rshift(z.w,w,7,1);
        z.w[6]|=sign()<<63;
        z.r=(r*.5+1.)*grow;
        return z;
    }
    Ball twice()const{return *this+*this;}
    void operator+=(const Ball&b){*this=*this+b;}
    void operator-=(const Ball&b){*this=*this-b;}
};
static_assert(sizeof(Ball)==64);
using Vec=vector<Ball>;

