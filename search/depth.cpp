// C++17. Enumerate the low 64-bit prefixes. Every unresolved zero goes to exact.py.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <ctime>
#include <cassert>
#include <algorithm>
using W=uint64_t;
struct Slot { int u=0,v=0; W x=1; };
Slot s[10];
int T,n,m;
W t, nodes[22], cuts, front, lastcalls;
int h[22];
void save(int e,int last){
    ++front;
    std::printf("%d %d %d %d %d",T,n,m,e,last);
    for(int i=0;i<n;++i) std::printf(" %d %d",s[i].u,s[i].v);
    std::puts("");
}
// z=A-tB mod 2^64. pos is the first slot still usable for another digit at lo.
void search(W z, int lo, int pos, int depth){
    ++nodes[depth];
    if(!z){save(lo,pos);return;}
    if(depth==2*n)return;
    const int b=__builtin_ctzll(z);
    h[depth]=std::max(h[depth],b);
    if(b<lo)return;
    // A completed numerator must be divisible by T. A partial product of
    // completed factors on the other side must divide it (and conversely).
    // No such arithmetic pruning is used here.
    if(depth==2*n-1) {
        ++lastcalls;
        for(int i=0;i<n;++i) if(!s[i].v){
            if (b<abs(s[i].u)+2 || (b==lo && i<pos)) return;
            W a=i<m ? W(1) : -t;
            for(int j=i<m?0:m;j<(i<m?m:n);++j) if(j!=i) a*=s[j].x;
            const W d=a<<b;
            if(z+d==0){s[i].v=b;save(b,i+1);}
            if(z-d==0){s[i].v=-b;save(b,i+1);}
            s[i].v=0;return;
        }
        assert(false);
    }
    for(int i=0;i<n;++i){
        Slot &r=s[i];
        if(r.v)continue;
        // Same side, identical not-yet-filled slots are indistinguishable.
        // At a tie of first exponents, + precedes -. Equal one-digit slots
        // receive a second digit in index order, leaving the rest unchanged.
        const int start=i<m?0:m;
        if(i>start && s[i-1].u==r.u && s[i-1].v==0){++cuts;continue;}
        const int first=std::max(lo+(i<pos),abs(r.u)+2);
        if(first>b) continue;
        W a=i<m ? W(1) : -t;
        for(int j=start;j<(i<m?m:n);++j) if(j!=i) a*=s[j].x;
        const Slot old=r;
        for(int e=first;e<=b;++e){
            // A term below b needs another term at the same column.
            if(e<b && i==n-1)continue;
            const W bit=W(1)<<e,d=a<<e;
            int& digit=old.u?r.v:r.u;
            if(old.u || i==start || s[i-1].u!=-e){
                digit=e; r.x=old.x+bit; search(z+d,e,i+1,depth+1);
            }
            digit=-e; r.x=old.x-bit; search(z-d,e,i+1,depth+1);
            r=old;
        }
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    T=std::atoi(argv[1]);n=std::atoi(argv[2]);m=std::atoi(argv[3]);
    assert(T>1 && T%2 && 1<=m && m<=n && n<=8);
    t=T%4==1?W(T):-W(T);
    search(1-t,2,0,0);
    std::fprintf(stderr,"DONE T=%d n=%d mul=%d front=%llu cpu=%.4f nodes",T,n,m,(unsigned long long)front,double(std::clock())/CLOCKS_PER_SEC);
    for(int i=0;i<=2*n;++i)std::fprintf(stderr," %llu",(unsigned long long)nodes[i]);
    std::fprintf(stderr," max_v2");
    for(int i=0;i<2*n;++i)std::fprintf(stderr," %d",h[i]);
    std::fprintf(stderr,"\n");
}
