"""Enumerate finite laws independently of the local bounds and check all cuts."""
from sampler import F,generate,threshold,random,plan,feedback_one_light
from itertools import combinations_with_replacement,product
from collections import defaultdict
def verify(w,b,rng):
    w=list(map(F,w));t=threshold(w,b);a=tuple(x/t for x in w)
    law=defaultdict(F)
    for v,p in generate(a):
        assert p>0 and min(v)>=0 and sum(v)==sum(a) and sum(x>0 for x in v)==b
        law[v]+=p
    assert sum(law.values())==1
    n=len(w)
    assert all(sum(p*v[i] for v,p in law.items())==a[i] for i in range(n))
    T=sum(x*(1-x) for x in a if x<1)
    worst=max(sum(p*sum((c-d)*s for c,d,s in zip(v,a,bits))**2
                   for v,p in law.items()) for bits in product([0,1],repeat=n))
    if 4*worst>F(3,2)*T:
        tail=[v for v in a if v<1]
        assert sum(tail)==1
        z=min((v for v in a if v>=1),default=F(2))
        hit=[sum(x*y for x,y in zip(tail,bits)) for bits in product([0,1],repeat=len(tail))]
        P=max(v*(1-v) for v in hit)
        # Compare with the actual certified adaptive-risk lower bound.
        if z*z>=2:
            assert worst==P
        else:
            rho=(z*z-1)/(z*z+2)
            x=max(tail)
            L=T+2*rho*x*(1-x)-rho**2*((1-x)**2-sum(v*v for v in tail)+x*x)
            assert 4*worst<=F(3,2)*L
    v=plan(w,b,rng)
    assert tuple(v.get(i,0)*sum(a) for i in range(n)) in law
    return 4*worst/T
if __name__=="__main__":
    rng=random.Random(20261223)
    cases=[([10,90,z],2) for z in (100,110,114,115,121,122,123,130)]
    cases+=[([43,42,15,z],2) for z in (110,115,135)]
    cases+=[([1,2,2,3,4,5],4),([1,1,1,1,1,1],4),([1,1,1,97,117],2)]
    for n in range(2,6):
        for w in combinations_with_replacement([1,2,6],n):
            for b in range(1,n):cases.append((w,b))
    cases+=[([1,1,48,50,z],2) for z in (100,101,108,121,137,141,142)]
    cases+=[([i,100-i,z],2) for i in (1,25,50) for z in (100,105,115,125,135,140,141,142)]
    ratios=[verify(w,b,rng) for w,b in cases]
    for b in (5,6,25,1000):
        for s in [F(1,1000),F(1,2),F(1)]:
            for r in range(20):
                seen=set()
                def read(i):
                    assert 0<=i<=b and i not in seen
                    seen.add(i)
                    return F(rng.randrange(11),10)
                assert 0<=feedback_one_light(b,s,read,rng)<=1 and len(seen)==b
    print(len(cases),'laws, all cuts, simulation support and 240 feedback trials passed')
