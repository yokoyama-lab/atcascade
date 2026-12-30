"""Exact slice of the subgroup on six chosen primes, 54 <= K <= 640.
Also certify a simultaneous-divisibility pattern for all k and l."""
from math import isqrt,gcd,prod
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
records=[]
a,b,c,d,e,f=(1567,2593,9883,71119,97685839,5009)
for p in (a,b,c,d,e,f):
    assert all(p%j for j in range(2,isqrt(p)+1))
for t in (2593,5009):
    cert=json.loads(Path(f'cert-{t}-640.json').read_text())
    assert cert['target']==t and cert['scale']==1 and cert['K']==640
    assert all(gcd(int(x),a*b*c*d*e*f)==1 for x,w in cert['terms'])
assert a*b == 2**22-2**17-1
assert 13*a*c == 2**27+2**26+1 and 13==2**3+2**2+1
assert b*d*e == 2**54+2**27+1
print('group elements ab, ac, bde verified. cross weights zero')
patterns=[]
for p in d,e:
    assert pow(2,81,p)==1 and pow(2,27,p)!=1
    cases={(i,j,s,t) for i in range(81) for j in range(81) for s in (1,-1) for t in (1,-1)
           if (2**i+s*2**j+t)%p==0}
    assert len(cases)==5
    patterns.append(cases)
    # Exclude structural squares and find the first other p^2 divisor through 150000. If k=81u+i, l=81v+j,
    # the equation divided by p is affine in u,v modulo p.
    A=((2**81-1)//p)%p
    assert A
    record=[(min(81*p,150001),-1,0,-1)] # basic minus; basic plus impossible by odd order
    for i,j,s,t in sorted(cases):
        F=(2**i+s*2**j+t)//p
        X=(A*2**i)%p; Y=(A*s*2**j)%p
        best=record[0][0]
        # For each u the least nonnegative v is the only one needed.
        inv=pow(Y,-1,p)
        for u in range(p+1):
            k=81*u+i
            if k>=best:break
            v=(-(F+u*X)*inv)%p
            l=81*v+j
            if 0<=l<k and k>=2:
                if s==-1 and t==1 and k==2*(l-1):continue
                record[0]=(k,l,s,t);break
    k,l,s,t=record[0]
    records.append(record[0])
    if k==150001:print(p,"no non-square exception through 150000");continue
    g=pow(2,k,p*p)+(s*pow(2,l,p*p) if s else 0)+t
    assert g%(p*p)==0
    print(p,'patterns',sorted(cases),'first nontrivial square divisor',record[0])
assert patterns[0]==patterns[1]
k,l,s,t=min(records)
assert (k,l,s,t)==(14364,6291,1,1)
assert k<81*min(d,e)
for p in d,e:
    print('at first',p,(pow(2,k,p*p)+s*pow(2,l,p*p)+t)%(p*p))
assert (pow(2,k,d**3)+pow(2,l,d**3)+1)%(d**3)!=0
assert (pow(2,k,e**2)+pow(2,l,e**2)+1)%(e**2)!=0
# Direct independent check of all square divisors through 14364 with a running table.
from collections import defaultdict
for p in (d,e):
    mod=p*p;old=defaultdict(list);z=1;extra=[];squares=[]
    for k in range(1,14365):
        old[z].append((k-1,1));old[-z%mod].append((k-1,-1))
        z=2*z%mod
        for t in (-1,1):
            assert (z+t)%mod
            for l,s in old.get((-t-z)%mod,[]):
                if k==1:continue
                if s==-1 and t==1 and k==2*(l-1):
                    assert (l-1)%81==0
                    squares.append(l-1)
                else:extra.append((k,l,s,t))
    assert squares==list(range(81,7183,81))
    assert extra==([(14364,6291,1,1)] if p==d else [])
    print('direct',p,len(squares),'common squares, exceptions',extra)
print('PASS')
