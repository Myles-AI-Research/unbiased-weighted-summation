"""Independent enumeration of every posterior in selected split-tail instances.
The checks use the joint distribution on all signs with exact rational masses.
"""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict

def check(weights,b,z):
    a,*s=weights
    m=len(s)
    assert sum(weights)==1 and z>=1 and z**2<=2
    rho=(z*z-1)/(z*z+2)
    lam=(1+rho)/(1-rho)
    n=m+b
    rows=[]
    for bits in product([-1,1],repeat=n):
        x=bits[0];ys=bits[1:m+1];h=z*sum(bits[m+1:])
        prob=Q(1,2**n)
        for y in ys:prob*=1-rho*x*y
        K=h+x+sum((y+rho*x)/(1-rho) for y in ys)
        L=h+a*x+sum(y*v for y,v in zip(ys,s))
        rows.append((bits,prob,K,L))
    assert sum(p for _,p,_,_ in rows)==1
    T=1-sum(t*t for t in weights)
    A=T+2*rho*a*(1-a)-rho**2*((1-a)**2-sum(t*t for t in s))
    assert m*lam-sum(p*(k-l)**2 for _,p,k,l in rows)==A
    count=0
    for sel in combinations(range(n),b):
        law=defaultdict(lambda:[0,0,0])
        for bits,prob,K,L in rows:
            bucket=law[tuple(bits[i] for i in sel)]
            bucket[0]+=prob;bucket[1]+=prob*K;bucket[2]+=prob*K*K
        for mass,first,second in law.values():
            assert mass>0 and mass*second-first**2>=mass**2*m*lam
            count+=1
    return count
if __name__=='__main__':
    count=0
    for z in [Q(1),Q(6,5),Q(707,500)]:
        for weights,b in [([1,1],2),([5,3,2],3),([4,2,2,1,1],4),([41,31,20,6,1,1],3)]:
            count+=check([Q(v,sum(weights)) for v in weights],b,z)
    print(count,'posterior cells checked')
    # Also test both extreme odds with many observations, without enumerating 2^j patterns.
    for k in range(1,51):
        g=Q(k,150)
        lam=1+2*g
        for j in range(1,101):
            assert (1+j*g)**2*4*lam**j/(1+lam**j)**2+(j-1)*g>=lam
    print('5000 odds checks passed')
