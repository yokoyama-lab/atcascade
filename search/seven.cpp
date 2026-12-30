// C++17. Search modulo 2^128. A zero residue is always marked as unresolved.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <ctime>
#include <cassert>
#include <algorithm>
using W=__uint128_t;
struct Slot { int u=0,v=0; W x=1; };
Slot s[10];
int T,n,m,limit;
W t; uint64_t nodes[22], cuts, front, pruned;
int h[22];
void save(int e,int last){
    ++front;
    std::printf("%d %d %d %d %d",T,n,m,e,last);
    for(int i=0;i<n;++i) std::printf(" %d %d",s[i].u,s[i].v);
    std::puts("");
}
// z=A-tB mod 2^128. pos is the first slot still usable for another digit at lo.
void search(W z, int lo, int pos, int depth, int ah, int bh){
    ++nodes[depth];
    if(!z){save(lo,pos);return;}
    if(depth==2*n)return;
    const int b=uint64_t(z)?__builtin_ctzll(uint64_t(z)):64+__builtin_ctzll(uint64_t(z>>64));
    h[depth]=std::max(h[depth],b);
    if(b<lo)return;
    const int room=2*n-depth;
    // Each side is at most 2^height, with strict inequality on tB.
    // If b<limit, the next event has exponent <limit.
    // The new height is <= max(ah,bh)+b+1.
    // Later heights grow by h -> 2h+1 at most.
    if(lo<limit && b<limit && (room==1 || ((std::max(ah,bh)+b+2)<<(room-2))<=limit)){
        ++pruned;return;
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
            const int dh=e+1-(old.u?abs(old.u)+1:0);
            const int na=ah+(i<m?dh:0),nb=bh+(i>=m?dh:0);
            // If e<b, next column must again be e.
            if(e<b && e<limit && (room==2 || (room>2 && ((std::max(na,nb)+e+2)<<(room-3))<=limit)))continue;
            if(old.u || i==start || s[i-1].u!=-e){
                digit=e; r.x=old.x+bit; search(z+d,e,i+1,depth+1,na,nb);
            }
            digit=-e; r.x=old.x-bit; search(z-d,e,i+1,depth+1,na,nb);
            r=old;
        }
    }
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    limit=std::atoi(argv[4]);
    T=std::atoi(argv[1]);n=std::atoi(argv[2]);m=std::atoi(argv[3]);
    assert(T>1 && T%2 && 1<=m && m<=n && n<=8);
    t=T%4==1?W(T):-W(T);
    search(1-t,2,0,0,0,32-__builtin_clz(unsigned(T)));
    std::fprintf(stderr,"DONE T=%d n=%d mul=%d front=%llu cpu=%.4f nodes",T,n,m,(unsigned long long)front,double(std::clock())/CLOCKS_PER_SEC);
    for(int i=0;i<=2*n;++i)std::fprintf(stderr," %llu",(unsigned long long)nodes[i]);
    std::fprintf(stderr," max_v2");
    for(int i=0;i<2*n;++i)std::fprintf(stderr," %d",h[i]);
    std::fprintf(stderr," threshold=%d pruned=%llu\n",limit,(unsigned long long)pruned);
}
