"""Exact bivariate checks for the last two reads. No floating point."""
import sympy as sp
from math import comb
v,y=sp.symbols('v y')
z=1+y
A=10+(1-2*y)*(2*v-1)**2
B=16+22*y+4*y**2
E=10+40*y
G=(z*z+2)**2
H=G-8*(z*z-1)
def C(v):return (1+z)*E+6*z*(2*v-1)
def D(v):return 2*B-A*(1-v)
def J(v):return (C(v)-E)**2*(1-v)
# Multiply mem by 8 G E^2 B^2 and anc by 16 G E^2 B^3.
def poly():
    M=(A*G*(2*E**2-(C(v)-2*E)**2)-H*B*E**2)*D(v)-2*A**2*G*J(v)
    N=((4*G-H)*B-4*A*G*z**2)*E**2*D(v)*D(1-v)-2*A**2*G*(J(v)*D(1-v)+J(1-v)*D(v))
    return sp.Poly(M,v,y),sp.Poly(N,v,y)
def coeff(p,x=0,t=1,n=None,m=None):
    # v=x+(t-x)u/(1+u), y=(5/12)w/(1+w), clear by (1+u)^n(1+w)^m.
    n=n or p.degree(v); m=m or p.degree(y)
    f=[[0]*(m+1) for _ in range(n+1)]
    for (i,j),c in p.terms():
        for k in range(i+1):
            a=c*comb(i,k)*x**(i-k)*t**k*5**j*12**(m-j)
            if a==0:continue
            for l in range(n-i+1):
                b=a*comb(n-i,l)
                for r in range(j,m+1):f[k+l][r]+=b*comb(m-j,r-j)
    return f
if __name__=='__main__':
    from fractions import Fraction as R
    for p,degrees in zip(poly(),[(7,11),(10,13)]):
        assert p.degree_list()==degrees
        values=[x for row in coeff(p) for x in row]
        assert min(values)>0
        print(degrees,len(values),'positive integer coefficients. Minimum',min(values))
    assert R(17,12)**2>=2 and R(11,16)*R(5,4)<1
    # Geometric tails of the cosh and sinh series for x <= 5/3.
    assert R(1,2)/(1-R(25,108))<=R(2,3)
    assert 1/(1-R(25,54))<=2
    assert R(31,60)**2<4*R(11,20)*R(1,5)
    print('analytic constants checked')
