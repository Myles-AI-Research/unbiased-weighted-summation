"""Small exact arithmetic for a+b sqrt(33) and the sharp final decision."""
from dataclasses import dataclass
from functools import total_ordering
from fractions import Fraction as F
from math import sqrt

def elem(x):return x if isinstance(x,Quad) else Quad(F(x))

@total_ordering
@dataclass(frozen=True,eq=False)
class Quad:
    a:F
    b:F=F(0)
    def __float__(self):return float(self.a)+sqrt(33)*float(self.b)
    def __neg__(self):return Quad(-self.a,-self.b)
    def __add__(self,x):
        x=elem(x)
        return Quad(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        x=elem(x)
        return Quad(self.a*x.a+33*self.b*x.b,self.a*x.b+self.b*x.a)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=elem(x)
        u=self*Quad(x.a,-x.b)
        den=x.a*x.a-33*x.b*x.b
        return Quad(u.a/den,u.b/den)
    def __rtruediv__(self,x):return elem(x)/self
    def __eq__(self,x):
        if not isinstance(x,(int,F,Quad)):return NotImplemented
        x=elem(x)
        return self.a==x.a and self.b==x.b
    def __hash__(self):
        return hash(self.a) if self.b==0 else hash((self.a,self.b))
    def __bool__(self):return self.a!=0 or self.b!=0
    def __pow__(self,n):
        if n==2:return self*self
        raise ValueError("only squares supported")
    def __lt__(self,x):
        u=self-x
        if u.b<0:return u.a<=0 or u.a*u.a<33*u.b*u.b
        return u.a<0 and u.a*u.a>33*u.b*u.b

root=Quad(F(0),F(1))
K=2*root-10

def settings(p,z):
    y=z-1
    alpha=((7-root)/2+F(17,250)*(1-2*y)*(2*p-1)**2)/(1+F(11,8)*y+y*y/4)
    eta=(root-1)/(16*(1+4*y))
    return alpha,eta

def choose(options,rng):
    # Refine one uniform draw in dyadic intervals. Probability of nontermination is zero.
    lo=F(0);length=F(1)
    assert all(p>0 for _,p in options) and sum(p for _,p in options)==1
    while True:
        length/=256
        lo+=rng.randrange(256)*length
        left=F(0)
        for label,p in options:
            right=left+p
            if left<=lo and lo+length<=right:return label
            left=right
