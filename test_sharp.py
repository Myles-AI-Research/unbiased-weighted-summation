"""Compare exact laws to the sharp benchmark and exercise the endpoint sampler."""
from sampler import F,random,threshold,generate,plan
from quadratic import K
from itertools import product
from collections import defaultdict

def check(masses,b,rng):
    w=list(map(F,masses))
    a=[x/threshold(w,b) for x in w]
    law=defaultdict(F)
    for v,p in generate(tuple(a),sharp=True):
        assert min(v)>=0 and sum(v)==sum(a) and sum(x>0 for x in v)==b and p>0
        law[v]+=p
    assert sum(law.values())==1
    for i,x in enumerate(a):assert sum(p*v[i] for v,p in law.items())==x
    for _ in range(10):
        chosen=plan(w,b,rng,sharp=True)
        assert len(chosen)==b and sum(chosen.values())==1
        assert tuple(chosen.get(i,0)*sum(a) for i in range(len(a))) in law
    V=max(sum(p*sum((x-y)*s for x,y,s in zip(v,a,bits))**2
              for v,p in law.items()) for bits in product([-1,1],repeat=len(a)))
    tail=[x for x in a if x<1]
    T=sum(x*(1-x) for x in tail)
    z=min((x for x in a if x>=1),default=F(2))
    lower=T
    if sum(tail)==1:
        if z>=F(14301,10000):
            P=max(u*(1-u) for u in [sum(x*t for x,t in zip(tail,bits))
                                for bits in product([0,1],repeat=len(tail))])
            lower=max(lower,2*(1+(z*z-1)/(z*z+1))*P)
        elif T<F(84,125):
            x=max(tail);r=(z*z-1)/(z*z+2)
            lower=T+2*r*x*(1-x)-r*r*((1-x)**2-sum(v*v for v in tail)+x*x)
    assert V<=K*lower
    # Split the entries outside the largest b-1 into two groups. Give the
    # two group signs correlation -1/4 and compare to unit coefficients.
    ordered=sorted(a,reverse=True)
    anchors=ordered[:b-1]
    rest=ordered[b-1:]
    loss=sum(max(0,1-t)**2 for t in anchors)
    for bits in product([0,1],repeat=len(rest)):
        if min(bits)==max(bits):continue
        d=1-sum(u*t for u,t in zip(rest,bits))
        e=1-sum(u*(1-t) for u,t in zip(rest,bits))
        lower=max(lower,F(15,16)-d**2-e**2+d*e/2-loss)
    assert V<=F(1489,1000)*lower
    return V/T
if __name__=='__main__':
    rng=random.Random(369841)
    assert check([1,1,2],2,rng)==K
    cases=[(v+[z],2) for v in ([50,50],[1,99],[33,33,34],[1,20,39,40],[34,33,32,1])
           for z in (100,101,123,141,142,143,144,200)]
    cases+=[([1,1,1,1,1],3),([1,2,3,4,5],3),([1,2,3,4,5],4),([1,1,1,1],1)]
    cases+=[([5000,5000,z],2) for z in (14299,14300,14301,14302)]
    cases+=[([4999,5000,1,9999,1],3),([38,62,100,100],3),([1,401,598,1400],2)]
    for w,b in cases:check(w,b,rng)
    print(1+len(cases),'complete quadratic-field laws and all cuts, with exact equality at (1,1,2)')
