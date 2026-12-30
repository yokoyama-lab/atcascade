"""Any residual divisible by 2^64 is continued over the integers, without NAF symmetry cuts."""
import sys,math
def value(u,v):
    return 1+sum((1<<abs(x))*(1 if x>0 else -1) for x in [u,v] if x)
def tail(slots,m,t,lo,pos):
    global visits
    visits+=1
    vals=[value(u,v) for u,v in slots]
    z=math.prod(vals[:m])-t*math.prod(vals[m:])
    if not z:
        assert abs(math.prod(vals[:m]))==abs(t*math.prod(vals[m:]))
        print('WITNESS',abs(t),list(map(abs,vals[:m])),list(map(abs,vals[m:])),slots,flush=True)
        return True
    b=(z&-z).bit_length()-1
    for i,(u,v) in enumerate(slots):
        if v:continue
        for e in range(max(lo+(i<pos),2+abs(u)),b+1):
            for sign in (1,-1):
                child=slots.copy()
                child[i]=(u,sign*e) if u else (sign*e,0)
                if tail(child,m,t,e,i+1):return True
    return False
visits=0
count=0
found=False
for line in sys.stdin:
    T,n,m,e,i,*xs=map(int,line.split())
    t=T if T%4==1 else -T
    assert len(xs)==2*n
    slots=list(zip(xs[::2],xs[1::2]))
    vals=[value(u,v) for u,v in slots]
    assert (math.prod(vals[:m])-t*math.prod(vals[m:]))%(2**64)==0
    count+=1
    if not found:found=tail(slots,m,t,e,i)
print('COMPLETE','front',count,'visits',visits,'found',found)
