"""Necessary conditions only. This does not search the remaining exponent ranges."""
from math import gcd,prod
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
T=1361
assert all(T%i for i in range(2,37))
D=(2**68+1)*(2**20+1)
Q,r=divmod((2**340+1)*17,D)
assert r==0 and Q%T==0 and Q//T>1 and gcd(Q//T,T)==1
assert pow(2,680,Q)==1 and all(gcd(Q,2**n-1)==1 for n in (340,136,40))
print('primitive orders: Q/1361 =',Q//T,'coprime to 1361; all primes in Q have order 680')
def cores(t):
    # A factor is a pair (signed value, first exponent or zero when full).
    # Missing factors can start on either side. No restrictions on X count here.
    states={((),(),1,s) for s in (1,-1)}
    for i in range(t):
        follow=set()
        for A,B,last,sign in states:
            R=prod(a for a,l in A)-sign*T*prod(a for a,l in B)
            assert R
            v=(R&-R).bit_length()-1
            for k in range(last,v+1):
                for d in [-2**k,2**k]:
                    for side in [0,1]:
                        factors=(A,B)[side]
                        def store(f):
                            f=tuple(sorted(f))
                            follow.add((f,B,k,sign) if not side else (A,f,k,sign))
                        store(factors+((1+d,k),))
                        for j,(a,l) in enumerate(factors):
                            if 0<l<k:
                                store(factors[:j]+((a+d,0),)+factors[j+1:])
        states=set()
        for A,B,last,sign in follow:
            R=prod(a for a,l in A)-sign*T*prod(a for a,l in B)
            assert R
            if R%(2**last)==0:
                states.add((A,B,last,sign))
        H=max(abs(prod(a for a,l in A))+T*abs(prod(a for a,l in B)) for A,B,last,sign in states)
        print('digits',i+1,'prefixes',len(states),'max H',H,'bound bits',H.bit_length())
    next_height=0
    for A,B,last,sign in states:
        a=prod(x for x,l in A)
        b=prod(x for x,l in B)*sign*T
        v=((a-b)&(b-a)).bit_length()-1
        next_height=max(next_height,abs(a)+abs(b)+(max(abs(a),abs(b))<<v))
    print('H after next digit at most',next_height,'bits',next_height.bit_length())
    return next_height
depth=4
H=cores(depth)
for e in range(6):
    valid=[s for s in range(max(e,7),21) if any(x<y for x,y in zip((7*s+16*e,s+3*e,34*s+82*e),(122,21,614)))]
    assert valid==list(range(7,21-3*e))
    if not 1<=e<=4:continue
    n=max(valid)+e
    print('extended',e,'stages',max(valid),'digits',n,'k strictly below',H.bit_length()*2**(n-depth-2))
print('PASS')
