"""Generate rational separating weights from the non-neutral residuals, offline."""
import math,sys,json
from pathlib import Path
from fractions import Fraction as F
from math import gcd
def generate(src):
    t,K=map(int,src.stem.split('-'))
    A=[]; W=[]; R=[]
    for line in src.read_text().splitlines():
        g,w,r=map(int,line.split())
        A.append(g);W.append(w);R.append(r)
    assert 1 not in R
    B=set()
    for x in set(R):
        while x!=1:
            for a in B:
                d=gcd(x,a)
                if d==1:continue
                if d==a:
                    x//=d
                else:
                    B.remove(a)
                    # d and a/d might have a common factor. Insert one and retry the other.
                    B.add(d)
                    x*=a//d
                break
            else:B.add(x);break
    piv={}
    for d in sorted(B,reverse=True):
        v={}
        for j,x in enumerate(R):
            k=0
            while x%d==0:k+=1;x//=d
            if gcd(x,d)!=1:raise ValueError((x,d))
            if k:v[j]=F(k)
        assert v
        coeff={d:F(1)}
        while v:
            a=min(v)
            if a not in piv:
                h=v[a];piv[a]=({i:u/h for i,u in v.items()},{i:u/h for i,u in coeff.items()});break
            eliminate(v,coeff,piv,a)
    goal={i:F(w) for i,w in enumerate(W)}
    sol={}
    while goal:
        i=min(goal)
        if i not in piv:
            print('FAILED',t,K,'row',A[i],'res',R[i]);return
        eliminate(goal,sol,piv,i)
    fac=math.lcm(*(w.denominator for w in sol.values()))
    items=[[str(d),int(fac*w)] for d,w in sorted(sol.items())]
    cert=dict(target=t,K=K,scale=fac,terms=items)
    Path(f'cert-{t}-{K}.json').write_text(json.dumps(cert,indent=1)+'\n')
    print('MADE',t,K,len(A),len(B),len(items),fac)
def eliminate(v,c,piv,a):
    weight=v[a]
    for r,col in zip([v,c],piv[a]):
        for k,u in col.items():
            r[k]=r.get(k,0)-weight*u
            if not r[k]:del r[k]
if __name__=='__main__':
    for f in sys.argv[1:]:generate(Path(f))
