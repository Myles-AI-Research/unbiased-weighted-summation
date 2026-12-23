"""Regenerate the exact polynomial identities used in Upper.lean."""
from bounds import poly,sp,comb
from pathlib import Path

preamble="""import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Terminal
noncomputable section
def c (z k v : ℝ) := 1/2 + z*(1/2+k*(2*v-1))
def D (a v : ℝ) := 1-a*(1-v)/2
def num (z k v : ℝ) := (c z k v-1/2)^2*(1-v)
def mem (a k d z v : ℝ) :=
  (a*(1/2-(c z k v-1)^2)-d)*D a v-a^2*num z k v
def anc (a k d z v : ℝ) :=
  (1-d-a*z^2)*D a v*D a (1-v) -
    a^2*(num z k v*D a (1-v)+num z k (1-v)*D a v)

def A (v y : ℝ) := 10+(1-2*y)*(2*v-1)^2
def B (y : ℝ) := 16+22*y+4*y^2
def E (y : ℝ) := 10+40*y
def G (y : ℝ) := ((1+y)^2+2)^2
def H (y : ℝ) := G y-8*((1+y)^2-1)
def C (v y : ℝ) := (2+y)*E y+6*(1+y)*(2*v-1)
def Dn (v y : ℝ) := 2*B y-A v y*(1-v)
def J (v y : ℝ) := (C v y-E y)^2*(1-v)
def M (v y : ℝ) :=
    (A v y*G y*(2*(E y)^2-(C v y-2*E y)^2)-H y*B y*(E y)^2)*Dn v y-
      2*(A v y)^2*G y*J v y
def N (v y : ℝ) :=
    ((4*G y-H y)*B y-4*A v y*G y*(1+y)^2)*(E y)^2*Dn v y*Dn (1-v) y-
      2*(A v y)^2*G y*(J v y*Dn (1-v) y+J (1-v) y*Dn v y)
"""
def powers(c):
    return ' + '.join(f'({x})*y^{j}' for j,x in enumerate(c) if x)
def gen(p,name):
    n,m=p.degree_list()
    defs=''
    terms=[]
    seen={}
    steps=''
    for a in range(n+1):
        c=[sum(p.nth(i,j)*comb(n-i,a-i) for i in range(a+1)) for j in range(m+1)]
        key=tuple(c)
        if key not in seen:
            f=seen[key]=name+str(a)
            f0=powers(c)
            h=[0]*m
            for j in range(m,0,-1):
                if c[j]<0:
                    h[j-1]=-c[j]/12
                    c[j-1]-=5*h[j-1]
                    c[j]=0
            assert c[0]>0
            defs+=f'''
def {f} (y : ℝ) := {f0}
lemma {f}_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ {f} y := by
  have h : {f} y = {powers(c)} + (5-12*y)*({powers(h)}) := by
    unfold {f}
    ring
  rw [h]
  positivity
'''
            steps+=f'  have h{f} := {f}_pos y hy hu\n'
        terms.append(f'v^{a}*(1-v)^{n-a}*{seen[key]} y')
    rhs=' +\n        '.join(terms)
    return defs+f'''
set_option maxHeartbeats 30000000 in
theorem {name}_pos (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ {name} v y := by
  have e : {name} v y =
        {rhs} := by
    unfold {name} {' '.join(seen.values())} {'Dn J C H G E B A'}
    ring
  rw [e]
{steps}  positivity
#print axioms {name}_pos
'''
def make():
    x,y=poly()
    return preamble+gen(x,'M')+gen(y,'N')
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    fn=root/'Upper.lean'
    fn.write_text(make()+(root/'scalar.inc').read_text(encoding='utf8'),encoding='utf8',newline='\n')
