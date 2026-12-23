"""Generate a second proof of the sharp terminal polynomial inequalities."""
from sharp import poly,Poly,comb,v,y,t,R,sign
from make_upper import preamble
from pathlib import Path
intro=preamble.split("def A (")[0].replace('namespace Terminal','namespace Sharp')+"""
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def A (v y t : ℝ) := (7-t)/2+17/250*(1-2*y)*(2*v-1)^2
def B (y : ℝ) := 1+11/8*y+y^2/4
def E (y : ℝ) := 1+4*y
def G (y : ℝ) := ((1+y)^2+2)^2
def H (y t : ℝ) := 4*(6-t)*G y-13/5*((1+y)^2-1)*((1+y)^2+2-41/40*((1+y)^2-1))
def C (v y t : ℝ) := (2+y)*E y+(1+y)*(t-1)*(2*v-1)/8
def Dn (v y t : ℝ) := 2*B y-A v y t*(1-v)
def J (v y t : ℝ) := (C v y t-E y)^2*(1-v)
def M (v y t : ℝ) :=
    (A v y t*G y*(2*(E y)^2-(C v y t-2*E y)^2)-H y t*B y*(E y)^2)*Dn v y t-
      2*(A v y t)^2*G y*J v y t
def N (v y t : ℝ) :=
    ((4*G y-H y t)*B y-4*A v y t*G y*(1+y)^2)*(E y)^2*Dn v y t*Dn (1-v) y t-
      2*(A v y t)^2*G y*(J v y t*Dn (1-v) y t+J (1-v) y t*Dn v y t)

lemma localize (t : ℝ) (ht : 0 ≤ t) (hr : t^2=33) :
    0 ≤ t-574456264653/100000000000 ∧ 0 ≤ 287228132327/50000000000-t := by
  constructor <;> nlinarith
"""

def positive(c):
    sums=[]
    for j,(a,b) in enumerate(c):
        if a==b==0:continue
        if b>=0:
            lo=R(574456264653,100000000000)
            h=f'({a+b*lo} + ({b})*(t-({lo})))'
            assert a+b*lo>0
        else:
            hi=R(574456264654,100000000000)
            h=f'({a+b*hi} + ({-b})*(({hi})-t))'
            assert a+b*hi>0
        sums.append(h+f'*y^{j}')
    return ' +\n        '.join(sums)

def gen(f,side,name):
    p=Poly(f.as_expr().subs(v,(1+side*v)/2),v,y,t)
    n,m,_=p.degree_list()
    inc=1 if n==7 else 2
    n//=inc
    c0=[[[0,0] for j in range(m+1)] for i in range(n+1)]
    for (i,j,k),x in p.terms():
        assert i%inc==0
        c0[i//inc][j][k%2]+=x*33**(k//2)
    defs=steps=''
    terms=[]
    for a in range(n+1):
        c=[[sum(c0[i][j][k]*comb(n-i,a-i) for i in range(a+1)) for k in range(2)] for j in range(m+1)]
        tag=name+str(a)
        f0=' + '.join(f'(({r})+({s})*t)*y^{j}' for j,(r,s) in enumerate(c) if r or s)
        h=[[0,0] for i in range(m)]
        for j in range(m,0,-1):
            if sign(*c[j])<0:
                for k in range(2):
                    h[j-1][k]=-c[j][k]
                    c[j-1][k]+=c[j][k]*R(4301,10000)
                    c[j][k]=0
        defs+=f'''
def {tag} (y t : ℝ) := {f0}
lemma {tag}_pos (y t : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 4301/10000-y)
    (ht : 0 ≤ t) (hr : t^2=33) : 0 ≤ {tag} y t := by
  obtain ⟨ha,hb⟩ := localize _ ht hr
  have e : {tag} y t =
        {positive(c)} + (4301/10000-y)*(
        {positive(h)}) := by unfold {tag};ring
  rw [e]
  positivity
'''
        steps+=f'  have h{tag} := {tag}_pos y t hy hu ht hr\n'
        terms.append(f'(v^{inc})^{a}*(1-v^{inc})^{n-a}*{tag} y t')
    rhs=' +\n        '.join(terms)
    var='((1+v)/2)' if side==1 else '((1-v)/2)'
    tags=' '.join(name+str(i) for i in range(n+1))
    h5='' if inc==1 else '    have h5 : t^5=1089*t := by rw [show t^5=t^4*t by ring,h4]\n'
    return defs+f'''
set_option maxHeartbeats 100000000 in
theorem {name}_pos (v y t : ℝ) ({'hv' if inc==1 else '_hv'} : 0 ≤ v^{inc}) (hw : 0 ≤ 1-v^{inc})
    (hy : 0 ≤ y) (hu : 0 ≤ 4301/10000-y) (ht : 0 ≤ t) (hr : t^2=33) :
    0 ≤ {name[0]} {var} y t := by
  have e : {name[0]} {var} y t =
        {rhs} := by
    have h3 : t^3=33*t := by rw [show t^3=t^2*t by ring,hr]
    have h4 : t^4=1089 := by rw [show t^4=(t^2)^2 by ring,hr];norm_num
{h5}    unfold {name[0]} {tags} Dn J C H G E B A
    ring_nf
    simp only [hr,h3,h4{',h5' if h5 else ''}]
    ring
  rw [e]
{steps}  positivity
#print axioms {name}_pos
'''
def make():
    M,N=poly(False)
    return intro+gen(M,1,'Mr')+gen(M,-1,'Ml')+gen(N,1,'Ns')
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    (root/'Sharp.lean').write_text(make()+(root/'sharp.inc').read_text(encoding='utf8'),encoding='utf8',newline='\n')
