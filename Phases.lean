import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace Phase
noncomputable section

/-- At mean zero and at the two endpoints, respectively. -/
def middle (s q : ℝ) := q+s^2*(1-q)/q
def edge (s q : ℝ) := 4*s^2*(1-q)/q

lemma amgm (s q : ℝ) (hq : 0 < q) : 2*s-s^2 ≤ middle s q := by
  unfold middle
  field_simp
  nlinarith [sq_nonneg (q-s)]

lemma threshold (s : ℝ) (hs : 0 < s) :
    edge s s ≤ 2*s-s^2 ↔ 2/3 ≤ s := by
  have e : edge s s - (2*s-s^2) = s*(2-3*s) := by
    unfold edge; field_simp; ring
  rw [← sub_nonpos,e]
  constructor
  · intro h
    by_contra! h'
    linarith [mul_pos hs (show 0 < 2-3*s by linarith)]
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)

lemma crossing (s q : ℝ) (hq : 0 < q) (he : q^2=3*s^2*(1-q)) :
    middle s q = 4*q/3 ∧ edge s q = 4*q/3 := by
  unfold middle edge
  constructor <;> field_simp <;> linarith

theorem minimizer (s p q : ℝ) (hp : 0<p) (hsp : s ≤ p)
    (hs : 0 < s) (hq : 0 < q) (he : p^2=3*s^2*(1-p)) :
    4*p/3 ≤ max (middle s q) (edge s q) := by
  have ⟨h,e⟩ := crossing _ _ hp he
  rcases le_total p q with l|l
  · refine le_max_of_le_left ?_
    rw [← h]
    unfold middle
    have u : 0 ≤ (q-p)*(p*q-s^2) := by
      apply mul_nonneg (by linarith)
      nlinarith
    field_simp
    nlinarith
  · refine le_max_of_le_right ?_
    rw [← e]
    unfold edge
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg s)]

lemma cap (s : ℝ) (hs : 0 < s) :
    edge s (4*s/(2+3*s)) = 2*s-s^2 ∧ edge s (2*s/(1+2*s)) = 2*s := by
  unfold edge
  constructor <;> field_simp <;> ring

lemma interior (s z : ℝ) (hs : 0 < s) (hz : s ≤ z) (hu : z ≤ 1) :
    let q := s/(1+s-z)
    q*(1-z^2)+s^2/q ≤ 2*s := by
  intro q
  have u : 0 < 1+s-z := by linarith
  have h : 0 ≤ s*(2*z-s) := mul_nonneg hs.le (by linarith)
  unfold q
  field_simp
  nlinarith

lemma diffuse (s q : ℝ) (hq : 0 < q) (he : q^2=(3-4*q)*s^2) :
    q+s^2/q = edge s q := by
  unfold edge
  field_simp
  linarith

lemma averaged (q a m s x : ℝ) (hq : 0 < q) (hu : q < 1) :
    q*(a-m+s*(1-q)*x/q)^2 + (1-q)*(q*(m-a)/(1-q)-s*x)^2 =
    q/(1-q)*(a-m+s*(1-q)*x/q)^2 := by
  have h : 0 < 1-q := by linarith
  field_simp
  ring

lemma endpoint (s q y : ℝ) (hq : 0 < q) (_hu : q < 1) (h : y ≤ 1) :
    let f := s^2*(1-q)/q*(1+y)^2+s^2/q*(1-y^2)
    f ≤ s^2/q^2 ∧ (q ≤ 1/2 → f ≤ edge s q) := by
  intro f
  constructor
  · unfold f
    field_simp
    nlinarith [sq_nonneg (s*(q*(1+y)-1))]
  · intro e
    unfold f edge
    have p : 0 ≤ 2-q*(3+y) := by nlinarith
    have hx := mul_nonneg (sq_nonneg s) (mul_nonneg (sub_nonneg.mpr h) p)
    field_simp
    nlinarith

#print axioms amgm
#print axioms threshold
#print axioms crossing
#print axioms minimizer
#print axioms cap
#print axioms interior
#print axioms diffuse
#print axioms averaged
#print axioms endpoint

/-- The three paths of Theorem 13. -/
theorem mix (S h z g x u c p q d₁ d₂ s : ℝ)
    (he : p*d₁+q*d₂=1) (ht : s*(p+q)<1) :
    s*p*(S-h+u+d₁*x)+s*q*(S-z*g+c+d₂*x)+
    (1-s*(p+q))*(S+s*(p*(h-u)+q*(z*g-c))/(1-s*(p+q))) = S+s*x := by
  have e : 0 < 1-s*(p+q) := by linarith
  rw [mul_add (1-s*(p+q)), mul_div_cancel₀ _ e.ne']
  linear_combination s*x*he

lemma central (l r h z x : ℝ) (hl : 0<l) (hr : r<1) (he : (1-r)*z^2=1+r) :
    l*r*(-h+x/l)^2+l*(1-r)^2*((r*h/(1-r)+x/(l*(1-r)))^2+z^2) =
    l*(r+r^2)*h^2 + (1+r)/l*x^2 + l*(1-r^2) := by
  have u : 0 < 1-r := by linarith
  have e : l*(1-r)^2*z^2=l*(1-r^2) := by
    linear_combination l*(1-r)*he
  rw [mul_add (l*(1-r)^2),e]
  field_simp
  ring

lemma extreme (d p q h x : ℝ) (h1 : 1/2 ≤ d) (hp : 0 ≤ p) (hp' : p ≤ d)
    (_hq : 0 ≤ q) (he : d*(p+q)=1) (hh : |h| ≤ 1) (hx : |x| ≤ 1) :
    p*(1-d-h+d*x)^2+q*d^2*(x-1)^2 ≤ 4*d := by
  have hd : 0 ≤ d := by linarith
  obtain ⟨hlo,hhi⟩ := abs_le.mp hh
  obtain ⟨xlo,xhi⟩ := abs_le.mp hx
  have u : p*(1-d-h+d*x)^2+q*d^2*(x-1)^2 ≤
      (1+h)/2*((1-x)/2*4*d) +
      (1-h)/2*((1-x)/2*(4*d+4*p*(1-2*d))+(1+x)/2*4*p) := by
    have a := mul_nonneg hp (show 0 ≤ 1-h^2 by nlinarith)
    have b := mul_nonneg hd (show 0 ≤ 1-x^2 by nlinarith)
    linear_combination a + b + d*(x-1)^2*he
  apply le_trans u
  have a := mul_nonneg (show 0 ≤ (1+h)/2 by linarith) (show 0 ≤ (1+x)/2*4*d by
    have hh' : 0 ≤ 1+x := by linarith
    positivity)
  have b := mul_nonneg (show 0 ≤ (1-h)/2 by linarith) (add_nonneg
      (mul_nonneg (show 0 ≤ (1-x)/2 by linarith) (show 0 ≤ 4*p*(2*d-1) by nlinarith))
      (mul_nonneg (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ 4*(d-p) by linarith)))
  linarith

lemma slack (r : ℝ) (hr : 0<r) (hu : r<1) :
    3*r < (1+r)*(1+r^3) := by
  have h : 0 < 1-r := by linarith
  nlinarith [sq_nonneg (r^2+r-1),show 0 < r^2*(1-r) by positivity]

#print axioms mix
#print axioms central
#print axioms extreme
#print axioms slack
end
end Phase
