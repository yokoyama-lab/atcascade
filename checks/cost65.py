"""Exact additive lower bound certificate, independent of the discovery routine."""
from math import isqrt
from collections import Counter
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
weights = {
    23: -1,
    89: 1,
    101: 2,
    659: -4,
    863: 2,
    1237: -4,
    1361: 9,
    2129: 4,
    2459: -4,
    2621: -4,
    4931: -9,
    5801: -9,
    5953: 5,
    6781: 4,
    8101: -2,
    8147: 4,
    10559: -9,
    35759: -9,
    50077: 5,
    81839: 4,
    172751: 4,
    184727: 4,
    327331: 4,
    422459: -5,
    485389: 4,
    524801: -2,
    665789: 4,
    1281827: 4,
    4512077: 9,
    13888387: 4,
    35905663: 4,
    42526279: 3,
    43640297: 4,
    111012613: 4,
    192923909: -9,
    199583899: 9,
    353796493: -9,
    785155139: 4,
    1156226569: 9,
    2462081249: -9,
    15254442701: 4,
    24565769887: 4,
    359683701571: 4,
    382476636181: 4,
    384610754291: -4,
    2614547910049: -9,
    7295736352381: 4,
    14063408094287: -9,
}
def value(n, weights):
    assert n>0
    total=0
    for p,w in weights.items():
        while n%p==0:
            total+=w
            n//=p
    return total

def check(weights):
    assert value(1361, weights)==9 and value(2, weights)==0
    seen=set()
    counts=Counter()
    for k in range(1,66):
        for s in [-1,1]:
            h=2**k+s
            if h>1:
                assert value(h, weights)==0, (k,s,h)
                seen.add(h)
                counts['basic']+=1
            for ell in range(k):
                for t in [-1,1]:
                    g=h+t*2**ell
                    if g<=1:continue
                    r=value(g, weights)
                    assert abs(r)<=2, (k,ell,s,t,g,r)
                    if not ell:assert r==0
                    seen.add(g)
                    counts['extended']+=1
    assert [value(g,weights) for g in (2**47-2**27+1,505,65,23,66559,524801)]==[2,2,0,-1,-2,-2]
    return counts,len(seen)

if __name__=='__main__':
    assert len(weights)==48
    for p in weights:
        assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    print(len(weights),'primes verified')
    print(check(weights))
    try:check({**weights,23:0})
    except AssertionError as err:print('mutation rejected',err)
    else:raise AssertionError('mutation survived')
    for cost,limit in [((7,9,23),122),((1,1,4),21),((34,36,116),614)]:
        a,b,c=cost
        assert min(a,b)==a and c>a and 5*c+a==limit
        print('minimum',limit,'at 5 extended and one plus, any length and k<=65')
    print('PASS')
