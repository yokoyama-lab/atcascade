// Check coprimality of the certificate against all neutral generators.
// Reads a decimal modulus and returns the gcd. Generates values by k,l and signs.
// Includes repetitions and 1, which cannot change coprimality.
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <cassert>
using namespace std;
using Z=mpz_class;
int val(Z a,int p){int n=0;while(a%p==0){n++;a/=p;}return n;}
struct Acc {
    vector<Z> stack;
    Z modulus;
    Acc(Z m):modulus(m){}
    void add(Z n){
        int j=0;
        for(;j<int(stack.size()) && stack[j]!=0;j++){
            n*=stack[j]; stack[j]=0;
            if(mpz_sizeinbase(n.get_mpz_t(),2)>2*mpz_sizeinbase(modulus.get_mpz_t(),2))n%=modulus;
        }
        if(j==int(stack.size()))stack.emplace_back();
        // use modulus to encode a zero residue in an occupied slot
        stack[j]=n==0?modulus:n;
    }
    Z result(){
        Z v=1; for(auto&x:stack)if(x!=0){v*=x;v%=modulus;}return gcd(v,modulus);
    }
};
int main(){
    int k,t; Z modulus;cin>>k>>t>>modulus;
    assert((t==2593||t==5009)&&k>=1&&modulus>1);
    Acc a(modulus); a.add(2);
    auto put=[&](const Z&g){
        if(g<=1)return;
        bool zero=t==5009? g%5009!=0 : val(g,1567)+val(g,71119)==val(g,2593)+val(g,9883);
        if(zero)a.add(g);
    };
    Z upper=1;
    for(int i=1;i<=k;i++){
        upper*=2;
        put(upper-1);put(upper+1);
        for(Z lower=1;lower<upper;lower*=2){
            put(upper+lower+1);put(upper+lower-1);
            put(upper-lower+1);put(upper-lower-1);
        }
    }
    cout<<a.result()<<endl;
}
