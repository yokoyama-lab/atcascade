#include <gmpxx.h>
#include <set>
#include <map>
#include <vector>
#include <iostream>
#include <fstream>
#include <string>
#include <cassert>
using namespace std;
using Z=mpz_class;
int v(Z n,int p){int a=0;while(mpz_divisible_ui_p(n.get_mpz_t(),p)){a++;n/=p;}return a;}
int phi(const Z&n,int t){return t==2593?v(n,1567)-v(n,2593)-v(n,9883)+v(n,71119):v(n,t);}
Z product(vector<Z>&a,int l,int r){
 if(l==r)return Z(1);
 if(r==l+1)return a[l];
 int m=(l+r)/2;
 return Z(product(a,l,m)*product(a,m,r));
}
int main(int argc,char**argv){
 set<Z>S={2};
 int start=1;
 for(int i=1;i<argc;i++){
 int K=stoi(argv[i]);
 for(int k=start;k<=K;k++){
 Z x=Z(1)<<k;
 for(int b:{1,-1}){
 if(x+b>1)S.insert(x+b);
 for(int l=0;l<k;l++)for(int a:{1,-1}){
 Z y=x+a*(Z(1)<<l)+b;if(y>1)S.insert(y);
 }}}
 start=K+1;
 for(int t:{2593,5009}){
 vector<Z>A,B;map<Z,int> P;
 for(auto &g:S){int z=phi(g,t);if(z){P[g]=z;A.push_back(g);}else B.push_back(g);}
 Z m=product(A,0,A.size()), z=product(B,0,B.size())%m;
 z=(t*z)%m;
 ofstream out(to_string(t)+"-"+to_string(K)+".tsv");
 int failed=0;
 for(auto&g:A){
 Z r=g,d;
 while((d=gcd(r,z))>1)r/=d;
 failed+=r==1;
 out<<g<<"\t"<<P[g]<<"\t"<<r<<"\n";
 }
 cout<<K<<" "<<t<<" total "<<S.size()<<" need "<<A.size()<<" naked "<<failed<<endl;
 }
 }
}
