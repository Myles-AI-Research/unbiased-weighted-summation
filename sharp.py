"""Quadratic-field verification for Sections 4.7 and 4.8. Exact signed coefficient tests."""
from sympy import symbols,Poly,Rational as R
from math import comb
v,y,t=symbols('v y t')
z=1+y
A=(7-t)/2+R(17,250)*(1-2*y)*(2*v-1)**2
B=1+R(11,8)*y+y*y/4
E=1+4*y
G=(z*z+2)**2
H=4*(6-t)*G-R(13,5)*(z*z-1)*(z*z+2-R(41,40)*(z*z-1))
def C(v):return (1+z)*E+z*(t-1)*(2*v-1)/8
def D(v):return 2*B-A*(1-v)
def J(v):return (C(v)-E)**2*(1-v)
def poly(clear=True):
    M=(A*G*(2*E**2-(C(v)-2*E)**2)-H*B*E**2)*D(v)-2*A**2*G*J(v)
    N=((4*G-H)*B-4*A*G*z**2)*E**2*D(v)*D(1-v)-2*A**2*G*(J(v)*D(1-v)+J(1-v)*D(v))
    if not clear:return [Poly(f,v,y,t) for f in (M,N)]
    return [Poly(f,v,y,t).clear_denoms(convert=True)[1] for f in (M,N)]

def sign(a,b):
    if a==0 and b==0:return 0
    if b>=0:return 1 if a>=0 or 33*b*b>a*a else -1
    return 1 if a>=0 and a*a>33*b*b else -1

def cert(f,h,w,localized=False):
    n,m,d=f.degree_list()
    c=[[[0,0] for j in range(m+1)] for i in range(n+1)]
    for (i,j,k),x in f.terms():c[i][j][k%2]+=int(x)*33**(k//2)
    def trans(n,x,y,den):
        # c_i u^i, u=(x+y*s)/(den*(1+s)), multiply by den^n*(1+s)^n
        return [[den**(n-i)*sum(comb(i,a)*x**(i-a)*y**a*comb(n-i,j-a)
                           for a in range(min(i,j)+1)) for i in range(n+1)] for j in range(n+1)]
    failures=zeros=cases=0
    for a in range(h):
        if localized and a in (2,):continue
        r=trans(n,a,a+1,h)
        rows=[[[sum(row[i]*c[i][j][k] for i in range(n+1)) for k in range(2)]
                      for j in range(m+1)] for row in r]
        for b in range(w):
            cols=trans(m,4301*b,4301*(b+1),10000*w)
            for u,row in enumerate(rows):
                for s,col in enumerate(cols):
                    result=sign(*(sum(row[j][k]*col[j] for j in range(m+1)) for k in range(2)))
                    if result==0:
                        assert b==s==0 and ((a==0 and u>=n-1) or (a==1 and u<=1))
                    zeros+=int(result==0);failures+=int(result<0);cases+=1
    return cases,zeros,failures
if __name__=='__main__':
    for p,count in zip(poly(),[192,308]):
        result=cert(p,2,1)
        print(p.degree_list(),'coefficients, zeros, negatives',result)
        assert result==(count,4,0)
    H+=R(26,100000)*G
    for p,count in zip(poly(),[384,616]):
        result=cert(p,5,1,localized=True)
        print('outside the middle fifth',result)
        assert result==(count,0,0)
    # Exact comparisons used in the sharpened proof.
    K=R(1489,1000)
    assert (K+10)**2<4*33
    assert 1+R(10000,14301)**2<K and R(1000,672)<K
    assert R(14301,10000)**2<1+3*R(35,100)
    assert R(672,328)<=R(41,20)
    assert R(328,1000)*R(672,1000)*R(8,7)>R(1,4)
    assert R(13,10)*R(16,7)<2*K
    assert 1/(2*(1-R(17,10)**2/12))<=R(68,100)
    assert 1/(1-R(17,10)**2/6)<=2
    assert R(5292,10000)**2<4*R(51,100)*R(1972,10000)
    print('scalar inequalities passed')
