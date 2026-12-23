"""One-sided lower bound for padding by large masses. Units of the small block sum to one."""
from four import X,I,Q,theta,combinations,product

L=[100,100,1088119428,1064484526,1373647475,165970901,956379813,100,100]
N=[2733649741,199848941,-958264368,-385533356,-1202913791,-873260301,-704840348,-541317422,541317420]
def idx(x):return 3*sum(x[:2])+sum(x[2:])
def cost(xs):
    l=sum(L[idx(x)] for x in xs);n=sum(N[idx(x)] for x in xs)
    return -Q(min(n,0)**2,4*l)
def bound(b):
    C=min(sum(cost([x for x in X if tuple(x[j] for j in J)==v])
              for v in product(range(2),repeat=b)) for J in combinations(I,b))
    D=sum(L[idx(x)]*theta(x)**2+N[idx(x)]*theta(x) for x in X)
    return (C-D)/sum(L[idx(x)] for x in X)
if __name__=='__main__':
    B,H=bound(3),bound(4)
    print(float(B),float(H),float(B-H))
    # With r extra anchors of mass 10^7*r each and split-off mass 10^(-8).
    assert B>Q('.02022099') and 0<=B-H<147000
    lower=B/(1+4*(B-H)/10**14)
    upper=Q('.02014574')+Q(1,600000000)
    assert lower>Q('.02022098') and upper<Q('.020145742')
    assert 1-Q('.020145742')/Q('.02022098')>Q('.00372')
    print('finite-size floor',float(lower))
    print('reduction floor',float(1-upper/lower))
