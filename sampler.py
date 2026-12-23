"""Outcome-independent design in Theorem 1, with exact finite random choices.
Pass rational masses. The returned dictionary has at most b entries and sums to 1.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import deque
import random

def threshold(w,b):
    if not 1<=b<len(w) or any(x<=0 for x in w):raise ValueError("invalid instance")
    t=sum(w)
    for j,x in enumerate(sorted(w,reverse=True)[:b]):
        if x*(b-j)<=t:return t/(b-j)
        t-=x
    raise AssertionError

def draw(options,rng):
    labels,weights=zip(*options)
    total=sum(weights)
    assert min(weights)>=0 and total>0
    # Successive exact Bernoulli decisions avoid a common denominator across
    # all possible paths. Rational bit complexity can still be considerable.
    for label,x in zip(labels,weights):
        p=x/total
        if rng.randrange(p.denominator)<p.numerator:return label
        total-=x
    raise AssertionError

def transitions(a,sharp=False):
    cutoff=F(84,125) if sharp else F(2,3)
    # In threshold units. None means a terminal coefficient vector.
    J=[i for i,x in enumerate(a) if 0<x<1]
    if not J:return None
    k=sum(a[i] for i in J)
    assert k.denominator==1
    H=[i for i,x in enumerate(a) if x>=1]
    if k==1:
        z=min((a[i] for i in H),default=F(2))
        T=sum(a[i]*(1-a[i]) for i in J)
        if z>1 and ((z>=F(14301,10000) if sharp else z*z>=2) or T>=cutoff):
            return [(tuple(x if x>=1 else F(i==j) for i,x in enumerate(a)),a[j]) for j in J]
    if len(J)>2:
        # Three edges of a triangle. A reciprocal variance law equalizes their costs.
        return ('pivot', [((i,j),1/min(a[i]*a[j],(1-a[i])*(1-a[j])))
                          for i,j in combinations(J[:3],2)])
    i,j=J
    h=min(H,key=a.__getitem__)
    y=a[h]-1
    alpha=(10+(1-2*y)*(2*a[i]-1)**2)/(16+22*y+4*y*y)
    eta=3/(10+40*y)
    if sharp:
        from quadratic import settings
        alpha,eta=settings(a[i],a[h])
    return triple(a,i,j,h,alpha,eta)

def pair(a,i,j):
    up=min(1-a[i],a[j]); down=min(a[i],1-a[j])
    def at(d):
        v=list(a);v[i]+=d;v[j]-=d
        return tuple(v)
    return [(at(up),down/(up+down)),(at(-down),up/(up+down))]

def triple(a,i,j,h,alpha,eta):
    def at(v,w):
        b=list(a)
        b[i]=v;b[j]=w;b[h]=1+a[h]-v-w
        return tuple(b)
    assert a[i]+a[j]==1 and a[h]>=1
    r=a[i]*a[j]*alpha
    def c(v):return F(1,2)+a[h]*(F(1,2)+eta*(2*v-1))
    def u(v):return (v-r*c(v))/(v-r/2)
    return [(at(c(a[i]),c(a[j])),r),(at(u(a[i]),0),a[i]-r/2),(at(0,u(a[j])),a[j]-r/2)]

def generate(a,rng=None,sharp=False):
    """An rng gives one draw; rng=None enumerates the law for small tests."""
    def choose(items):
        if rng is not None:
            if sharp:
                from quadratic import choose as exact_choice
                return [(exact_choice(items,rng),F(1))]
            return [(draw(items,rng),F(1))]
        total=sum(x for _,x in items)
        return [(v,x/total) for v,x in items]
    while True:
        t=transitions(a,sharp)
        if not t:
            yield a,F(1)
            return
        if isinstance(t,list):
            yield from choose(t)
            return
        if rng is not None:
            a=draw(pair(a,*draw(t[1],rng)),rng)
            continue
        for ij,p in choose(t[1]):
            for b,q in pair(a,*ij):
                for c,r in generate(b,sharp=sharp):yield c,p*q*r
        return

def plan(masses,b,rng=None,sharp=False):
    """Return fixed normalized coefficients. sharp=True uses Q(sqrt(33))."""
    cutoff=F(84,125) if sharp else F(2,3)
    w=list(map(F,masses))
    scale=threshold(w,b)
    a=tuple(x/scale for x in w)
    rng=rng if rng is not None else random.SystemRandom()
    active=deque(i for i,x in enumerate(a) if x<1)
    v=list(a)
    k=sum(v[i] for i in active)
    T=sum(v[i]*(1-v[i]) for i in active)
    # Stop at the initial one-slot case if it is better handled by a
    # proportional draw. On later entry to k=1 a unit anchor is present.
    z=min((x for x in a if x>=1),default=F(2))
    if k==1 and z>1 and (T>=cutoff or (z>=F(14301,10000) if sharp else z*z>=2)):
        j=draw([(i,a[i]) for i in active],rng)
        for i in active:v[i]=F(i==j)
    else:
        while len(active)>=3:
            t=[active.popleft() for _ in range(3)]
            i,j=draw([((i,j),1/min(v[i]*v[j],(1-v[i])*(1-v[j])))
                      for i,j in combinations(t,2)],rng)
            v[i],v[j]=draw(pair((v[i],v[j]),0,1),rng)
            active.extendleft(i for i in reversed(t) if 0<v[i]<1)
        if active:
            if sharp:
                from quadratic import choose as exact_choice
                v=exact_choice(transitions(tuple(v),True),rng)
            else:v=draw(transitions(tuple(v)),rng)
    assert sum(v)==sum(a) and min(v)>=0 and sum(x>0 for x in v)==b
    mass=sum(a)
    return {j:x/mass for j,x in enumerate(v) if x>0}

def feedback_one_light(b,s,read,rng):
    """Proposition 6. Indices 0..b-1 heavy, b light. read returns a probability."""
    s=F(s)
    assert b>=5 and 0<s<=1
    j=rng.randrange(b)
    S=sum(2*F(read(i))-1 for i in range(b) if i!=j)
    a=max(F(-1,2),min(F(1,2),S/(b-1)))
    t=1/(1-abs(a))
    if draw([(True,s*t),(False,F(1))],rng):
        Z=S+a+(1/t+s)*(2*F(read(b))-1)
    else:
        h=2*F(read(j))-1
        Z=S+h+s*t*(h-a)
    assert abs(Z)<=b+s
    return (1+Z/(b+s))/2
