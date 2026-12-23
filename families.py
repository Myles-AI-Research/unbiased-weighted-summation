"""Finite implementations for the one-light and diffuse limits (floating point).
For the exact universal design and the exact finite one-light guarantee use sampler.py.
"""
from math import sqrt
from random import Random

def chance(s,v,feedback,diffuse=False):
    if diffuse:threshold=.5
    else:threshold=2/3
    if s>=threshold:return s
    if not feedback:
        return s*(sqrt(3+4*s*s)-2*s) if diffuse else s*(sqrt(12+9*s*s)-3*s)/2
    cap=2*s/(1+2*s) if diffuse else 4*s/(2+3*s)
    return min(cap,max(s,s/(s+max(0.,1-abs(v)))))

def rule(b,s,read,rng,feedback=True,diffuse=False):
    """Read b of b+1 entries. To split, choose the last representative by mass
    in advance. The b unit masses are first. Works under the paper's sufficient
    range condition. If it fails, use the independent design in sampler.plan.
    """
    if not (b>=2 and 0<s<1):raise ValueError('requires b>=2 and 0<s<1')
    top=chance(s,1,feedback,diffuse)
    if (b-1)*s*(1-top)/top+s<2*top/(1-top):
        raise ValueError('use fixed rounding at this size')
    j=rng.randrange(b)
    coin=rng.random()
    def qa(v):
        q=chance(s,v,feedback,diffuse)
        r=1+s-s/q
        return q,min(r,max(-r,v))
    h=[2*read(i)-1 for i in range(b) if i!=j]
    pre=sum(h)
    q,a=qa(pre/(b-1))
    if coin<q:
        Y=pre+a+s/q*(2*read(b)-1)
    else:
        h.append(2*read(j)-1)
        S=sum(h);num=den=0.
        for x in h:
            q,a=qa((S-x)/(b-1))
            num+=q*(x-a);den+=1-q
        Y=S+num/den
    out=(1+Y/(b+s))/2
    assert -1e-10<=out<=1+1e-10
    return min(1.,max(0.,out))

class Path:
    def __init__(self,j,coin,data):
        self.j,self.coin,self.data,self.seen=j,coin,data,set()
    def randrange(self,b):return self.j
    def random(self):return self.coin
    def read(self,i):
        assert i not in self.seen
        self.seen.add(i)
        return self.data[i]

def test(b,s,u,feedback,diffuse):
    mean=risk=0.
    mu=(sum(u[:b])+s*u[b])/(b+s)
    for j in range(b):
        m=sum(2*u[i]-1 for i in range(b) if i!=j)/(b-1)
        q=chance(s,m,feedback,diffuse)
        for coin,p in [(0.,q),(1.,1-q)]:
            path=Path(j,coin,u)
            val=rule(b,s,path.read,path,feedback,diffuse)
            assert len(path.seen)==b and (b in path.seen)==(coin==0.)
            mean+=val*p/b
            risk+=p*(val-mu)**2/b
    assert abs(mean-mu)<1e-12
    return risk*4*(b+s)**2

if __name__=='__main__':
    assert chance(1e-20,1.,True)==2e-20
    r=Random(67584)
    for s in (.001,.25,.5,2/3,.8):
        b=48
        data=[[0.]*k+[1.]*(b-k)+[x] for k in range(b+1) for x in (0.,1.)]
        data+=[[r.random() for _ in range(b+1)] for _ in range(8)]
        for diffuse in (False,True):
            for fb in (False,True):
                v=max(test(b,s,row,fb,diffuse) for row in data)
                print('s',round(s,6),'diffuse rule',diffuse,'feedback',fb,'sample maximum sign risk',round(v,8))
    print('2120 inputs including all heavy counts, both endpoints and real probes')
