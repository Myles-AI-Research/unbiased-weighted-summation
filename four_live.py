"""Exact three-read oracle for (1,1,2,2)/6 on the entire probability cube."""
from functools import lru_cache
from fractions import Fraction as Q
from math import prod
from random import Random
from four import I,X,policy,theta
from sampler import draw

@lru_cache(maxsize=2)
def tables(feedback):
    args=('.16332','.13818','.3122') if feedback else ('.166494','.166494','.348499')
    a,b,c=map(Q,args)
    return a,b,*policy(a,b,c)

def final(P,U,omit,u):
    def mix(tab):
        return sum(tab[omit][x]*prod((u[i] if x[i] else 1-u[i]) for i in u)
                   for x in X if x[omit]==0)
    mass=mix(P)
    assert mass>0
    return mass,mix(U)/mass

def third(a,b,l,h,u):
    agree=u[l]*u[h]+(1-u[l])*(1-u[h])
    return agree*a+(1-agree)*b

def sample(read,rng,feedback=True):
    a,b,P,U=tables(feedback)
    l=rng.randrange(2);h=rng.randrange(2,4)
    u={i:Q(read(i)) for i in (l,h)}
    t=third(a,b,l,h,u)
    k,j=draw([((1-l,5-h),t),((5-h,1-l),1-t)],rng)
    u[k]=Q(read(k))
    return final(P,U,j,u)[1]

def test(y,feedback,rng):
    a,b,P,U=tables(feedback)
    prob=[0]*4
    for l in (0,1):
        for h in (2,3):
            t=third(a,b,l,h,y)
            prob[5-h]+=t/4
            prob[1-l]+=(1-t)/4
    law=[final(P,U,j,{i:y[i] for i in I if i!=j}) for j in I]
    assert prob==[p for p,v in law]
    mean=sum(p*v for p,v in law)
    assert sum(prob)==1 and mean==theta(y)
    assert all(0<=v<=1 for p,v in law)
    assert sum(p*(v-mean)**2 for p,v in law)<Q('.02014574' if feedback else '.02022102')
    seen=set()
    def read(i):
        assert i not in seen
        seen.add(i)
        return y[i]
    outcome=sample(read,rng,feedback)
    assert len(seen)==3 and law[next(iter(set(I)-seen))][1]==outcome

if __name__=='__main__':
    rng=Random(191)
    data=X+[[Q(rng.randrange(101),100) for j in I] for _ in range(64)]
    for bits in data:
        for f in (True,False):test(bits,f,rng)
    print('160 exact four-entry replay and live-query checks passed')
