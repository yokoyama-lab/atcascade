"""No stage smaller than the minimum possible peak suffices in combination,
even with arbitrary repetitions and inverses. Python standard library only."""
from math import gcd, prod, isqrt
from itertools import permutations
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
B=2**47-2**27+1
def small(M):
    # Lightest value at exponent k is 2^(k-1)-1.
    result={2}
    k=1
    while (1<<(k-1))-1<M:
        x=1<<k
        for a in (1,-1):
            result.add(x+a)
            for ell in range(k):
                result.update((x+(1<<ell)+a,x-(1<<ell)+a))
        k+=1
    return {g for g in result if 1<g<M}
witnesses=[(89,11,2047,[2047,-23]),(337,14,16513,[16513,-49]),
           (1361,47,B,[B,-524801,-23,505,-66559,-65]),
           (1361,47,B,[B,-524801,-23,1919,-66559,-247])]
plan=[(33555455,4931),(134217737,5801),(17179803647,35759),
      (17592152489983,192923909),(70368744177669,2462081249),
      (70368742080511,4512077),(8796093022719,10559)]
for t,k,M,ops in witnesses:
    assert 1<t and all(t%p for p in range(2,isqrt(t)+1))
    S=small(M)
    print('target',t,'M',M,'#smaller',len(S),'divisible',sorted(g for g in S if g%t==0))
    if t==1361:
        for g,d in plan:
            assert g in S and d>1 and g%d==0 and gcd(d,t)==1
            assert all(gcd(d,f)==1 for f in S if f!=g)
            S.remove(g)
    assert all(g%t for g in S)
    assert 2**(k-1)+2**(k-2)+1<M
    assert set(map(abs,ops))<=small(M+1)
    assert prod(g for g in ops if g>0)==t*prod(-g for g in ops if g<0)
    paths=[]
    for perm in permutations(ops):
        u=1;peak=1
        for op in perm:
            if op>0:u*=op
            elif u%(-op):break
            else:u//=(-op)
            peak=max(peak,u)
        else:
            assert u==t
            paths.append((peak,perm))
    assert min(paths)[0]==M and (M,tuple(ops)) in paths
    print('OK minimum k',k,'minimum peak',M,'peak bits',M.bit_length(),'valid permutations',len(paths),'optimal permutations',sum(u==M for u,p in paths))
assert 505*247==1919*65
print('PASS')
