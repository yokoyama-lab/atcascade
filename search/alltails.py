"""Read all 1361, six-slot, two-forward records. No early exit on the first solution."""
from pathlib import Path
import math,hashlib
def element(pair):
    return 1+sum((-1 if e<0 else 1)*2**abs(e) for e in pair if e)
def totals(x):
    return math.prod(map(element,x[:2]))-1361*math.prod(map(element,x[2:]))
def walk(x,lo,pos):
    global count,maxval,most
    count+=1
    z=totals(x)
    if not z:
        room=sum(e==0 for r in x for e in r)
        most=max(most,room)
        print('hit',room,x,flush=True)
        sols.add((tuple(sorted(abs(element(p)) for p in x[:2])),tuple(sorted(abs(element(p)) for p in x[2:]))))
        # A single change at one position gives a nonzero multiple of a power of two.
        return
    w=(z&-z).bit_length()-1
    maxval=max(maxval,w)
    for i,(a,b) in enumerate(x):
        if b:continue
        for e in range(max(abs(a)+2,lo+int(i<pos)),w+1):
            for sign in [-1,1]:
                nxt=x.copy()
                nxt[i]=(a,e*sign) if a else (e*sign,0)
                walk(nxt,e,i+1)
count=maxval=most=0
sols=set()
src=Path("candidates.txt")
print('input',hashlib.sha256(src.read_bytes()).hexdigest())
data=src.read_text().splitlines()
assert len(data)==3434
for row in data:
    T,n,m,lo,pos,*digits=map(int,row.split())
    assert (T,n,m,len(digits))==(1361,6,2,12)
    x=list(zip(digits[::2],digits[1::2]))
    assert totals(x)%(1<<64)==0
    walk(x,lo,pos)
print('visited',count,'max order at nonzero',maxval,'max room at hit',most,'solutions',len(sols))
for a,b in sorted(sols):
    assert math.prod(a)==1361*math.prod(b)
    print(a,b)
print('UNIQUE' if len(sols)==1 and most<=1 else 'REVIEW')
