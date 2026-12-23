"""Independent rational tree dual and exact polynomial extension. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict
from math import lcm
X=list(product(range(2),repeat=4))
I=range(4)
def theta(x):return Q(x[0]+x[1]+2*x[2]+2*x[3],6)
def lower(feedback):
    if feedback:
        lam=[43,84,10703282383,5160847960,14487510755,5160847960,10703282383,84,43]
        nu=[18389224380,3850660859,-10533650484,2100135919,-14487510755,-12421831840,-10872914281,-3850661028,-18389224466]
    else:
        lam=[60,110,10222774818,6152104490,13736507978,6152104490,10222774818,110,60]
        nu=[18503550125,3705908603,-10831324887,778957620,-13736507978,-13083166601,-9614224748,-3705908823,-18503550245]
    def cost(xs,depth):
        if depth==3:
            a=sum(L[x] for x in xs)
            b=sum(N[x] for x in xs)
            z=min(1,max(0,Q(-b,2*a)))
            return a*z*z+b*z
        return min(sum(cost([x for x in xs if x[j]==i],depth+1) for i in [0,1])
                   for j in I if len({x[j] for x in xs})==2)
    def idx(x):return 3*sum(x[:2])+sum(x[2:])
    L={x:lam[idx(x)] for x in X}
    N={x:nu[idx(x)] for x in X}
    assert min(L.values())>0
    if feedback:
        best=cost(X,0)
    else:
        best=min(sum(cost([x for x in X if tuple(x[j] for j in J)==v],3)
                     for v in product(range(2),repeat=3)) for J in combinations(I,3))
    return (best-sum(L[x]*theta(x)**2+N[x]*theta(x) for x in X))/sum(L.values())

def policy(alpha,beta,a):
    b=beta*(1-a)/(alpha+beta)
    c=(Q(1,3)-beta*(1-a))/(1-beta)
    d=(Q(2,3)-beta*a)/(2-alpha-beta)
    assert all(0<v<1 for v in [alpha,beta,a,b,c,d])
    def value(x,j):
        ones=sum(x)-x[j]
        if ones==0:return Q(0)
        if ones>=2:return 1-value(tuple(1-y for y in x),j)
        if j<2:return c if x[1-j] else d
        return a if x[5-j] else b
    P=[defaultdict(Q) for _ in I];U=[{} for _ in I]
    for x in X:
        for l,h in product([0,1],[2,3]):
            p=alpha if x[l]==x[h] else beta
            P[5-h][x]+=p/4
            P[1-l][x]+=(1-p)/4
        for j in I:U[j][x]=P[j][x]*value(x,j)
        assert sum(p[x] for p in P)==1 and sum(u[x] for u in U)==theta(x)
    for j,x in product(I,X):
        y=tuple(k^int(i==j) for i,k in enumerate(x))
        assert P[j][x]==P[j][y] and U[j][x]==U[j][y]
    return P,U

# Use exponent slots of 4 bits each. All exponents are at most 6.
def pack(t):
    return {sum(x[i]<<(4*i) for i in I):int(v) for x,v in t.items()}
def mul(*factors):
    z={0:1}
    for f in factors:
        h=defaultdict(int)
        for i,a in z.items():
            for j,b in f.items():h[i+j]+=a*b
        z=h
    return z
def upper(alpha,beta,a,R):
    P,U=policy(alpha,beta,a)
    D=lcm(R.denominator,6,*(v.denominator for t in P+U for v in t.values()))
    p=[pack({x:D*v for x,v in t.items()}) for t in P]
    u=[pack({x:D*v for x,v in t.items()}) for t in U]
    th=pack({x:D*theta(x) for x in X})
    one=pack(dict.fromkeys(X,D))
    # D^6 times (R + theta^2) prod P - sum U_j^2 prod_{i != j} P_i.
    residual=mul(th,th,*p)
    for k,v in mul(one,one,*p).items():
        assert v%R.denominator==0
        residual[k]+=v*R.numerator//R.denominator
    for j in I:
        for k,v in mul(u[j],u[j],one,*(p[i] for i in I if i!=j)).items():residual[k]-=v
    assert len(residual)==7**4 and min(residual.values())>0
    return max(sum(u0[x]**2/p0[x] for u0,p0 in zip(U,P))-theta(x)**2 for x in X)
if __name__=='__main__':
    assert Q('.00372')<1-Q('.02014574')/Q('.020221')
    assert 1-Q('.02014555')/Q('.02022102')<Q('.00374')
    for a in (False,True):
        lb=lower(a)
        print('lower',float(lb))
        if a:
            ub=Q('0.02014574')
            v=upper(Q('0.16332'),Q('0.13818'),Q('0.3122'),ub)
            assert lb>Q('.02014555')
        else:
            ub=Q('0.02022102')
            v=upper(Q('0.166494'),Q('0.166494'),Q('0.348499'),ub)
            assert lb>Q('.020221')
        assert lb<=v<ub
        print('worst vertex',float(v),'continuous upper',float(ub))
