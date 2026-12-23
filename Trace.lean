import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Triangular rounding on arbitrary finite trees of such moves. Evaluate on one
   sign vector, with running signed total S and inclusion trace T. -/
namespace Trace
noncomputable section

structure Frac where
  val : ℝ
  lo : 0 < val
  hi : val < 1

def bit (x : Bool) : ℝ := if x then 1 else -1

def up (p q : Frac) := min (1-p.val) q.val
def down (p q : Frac) := min p.val (1-q.val)
def rate (p q : Frac) := 1/(up p q*down p q)
lemma pos (p q : Frac) : 0 < up p q ∧ 0 < down p q ∧ 0 < rate p q := by
  have a : 0 < up p q := lt_min (by linarith [p.hi]) q.lo
  have b : 0 < down p q := lt_min p.lo (by linarith [q.hi])
  exact ⟨a,b,one_div_pos.mpr (mul_pos a b)⟩

lemma variance (p q : Frac) :
    up p q*down p q = min (p.val*q.val) ((1-p.val)*(1-q.val)) := by
  unfold up down
  rcases le_total (p.val+q.val) 1 with h|h
  · rw [min_eq_right (by linarith : q.val ≤ 1-p.val),
        min_eq_left (by linarith : p.val ≤ 1-q.val),min_eq_left (by nlinarith)]
    ring
  · rw [min_eq_left (by linarith : 1-p.val ≤ q.val),
        min_eq_right (by linarith : 1-q.val ≤ p.val),min_eq_right (by nlinarith)]

def after (p q : Frac) (T d : ℝ) := T+2*d*(q.val-p.val)-2*d^2
lemma trace_change (p q : Frac) (T d : ℝ) :
    after p q T d = T-p.val*(1-p.val)-q.val*(1-q.val)+
      (p.val+d)*(1-(p.val+d))+(q.val-d)*(1-(q.val-d)) := by
  unfold after;ring

inductive Tree where
  | stop
  | step (p q r : Frac) (x y z : Bool) (a b c d e f : Tree)

abbrev Pay := ℝ → ℝ → ℝ
def branch (p q : Frac) (x y : Bool) (f g : Pay) (S T : ℝ) :=
  let a := up p q
  let b := down p q
  let u := bit x-bit y
  rate p q * ((b * f (S+a*u) (after p q T a) +
              a * g (S-b*u) (after p q T (-b)))/(a+b))

def run (h : Pay) : Tree → Pay
  | .stop => h
  | .step p q r x y z a b c d e f => fun S T =>
    (branch p q x y (run h a) (run h b) S T +
     branch q r y z (run h c) (run h d) S T +
     branch r p z x (run h e) (run h f) S T) /
    (rate p q+rate q r+rate r p)

def mean : Pay := fun S _ => S
def energy : Pay := fun S T => S^2+4/3*T

lemma branch_mean (p q : Frac) (x y : Bool) (S T : ℝ) :
    branch p q x y mean mean S T = rate p q*S := by
  obtain ⟨ha,hb,_⟩ := pos p q
  have h := add_pos ha hb
  unfold branch mean
  dsimp
  field_simp
  ring

theorem unbiased (t : Tree) : run mean t = mean := by
  induction t with
  | stop => rfl
  | step p q r x y z a b c d e f ha hb hc hd he hf =>
    funext S T
    have h := add_pos (add_pos (pos p q).2.2 (pos q r).2.2) (pos r p).2.2
    rw [run,ha,hb,hc,hd,he,hf]
    dsimp only
    rw [branch_mean,branch_mean,branch_mean]
    unfold mean
    field_simp

lemma mono (p q : Frac) (x y : Bool) (S T : ℝ) (f g : Pay)
    (hf : ∀ s t, f s t ≤ energy s t) (hg : ∀ s t, g s t ≤ energy s t) :
    branch p q x y f g S T ≤ branch p q x y energy energy S T := by
  have ⟨ha,hb,hr⟩ := pos p q
  unfold branch
  dsimp
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (hf _ _) hb.le)
      (mul_le_mul_of_nonneg_left (hg _ _) ha.le)) (add_pos ha hb).le) hr.le

lemma exact_cost (p q : Frac) (x y : Bool) (S T : ℝ) :
    branch p q x y energy energy S T =
        rate p q * energy S T + (bit x-bit y)^2-8/3 := by
  obtain ⟨ha,hb,_⟩ := pos p q
  have h := add_pos ha hb
  unfold branch rate energy after
  dsimp
  field_simp
  ring

lemma cut (x y z : Bool) :
    (bit x-bit y)^2+(bit y-bit z)^2+(bit z-bit x)^2 ≤ 8 := by
  cases x <;> cases y <;> cases z <;> norm_num [bit]

theorem potential (t : Tree) : ∀ S T, run energy t S T ≤ energy S T := by
  induction t with
  | stop => exact fun _ _ => le_rfl
  | step p q r x y z a b c d e f ha hb hc hd he hf =>
    intro S T
    have h := add_pos (add_pos (pos p q).2.2 (pos q r).2.2) (pos r p).2.2
    rw [run,div_le_iff₀ h]
    apply le_trans (add_le_add (add_le_add (mono p q x y S T _ _ ha hb)
      (mono q r y z S T _ _ hc hd)) (mono r p z x S T _ _ he hf))
    rw [exact_cost,exact_cost,exact_cost]
    linarith [cut x y z]

/-- Two completions of a transcript missing a mass M. -/
lemma miss (M y u : ℝ) :
    M^2/2 ≤ (y-u)^2+(y-u-M)^2 := by
  nlinarith [sq_nonneg (2*(y-u)-M)]

lemma padded (R B H u : ℝ) (_hr : 0 ≤ R) (hu : 0 ≤ u) (hb : 0.02022099 < B)
    (h : B-H < 147000) (hp : u ≤ 4*R/10^14)
    (hc : (1-u)*B+u*H ≤ R) : 0.02022098 < R := by
  nlinarith [mul_le_mul_of_nonneg_left h.le hu]

lemma gain (F A : ℝ) (hf : 0.02022098 < F) (ha : A < 0.020145742) :
    0.00372 < 1-A/F := by
  have hp : 0 < F := by linarith
  field_simp
  linarith

#print axioms variance
#print axioms trace_change
#print axioms unbiased
#print axioms potential
#print axioms miss
#print axioms padded
#print axioms gain

end
end Trace


namespace Selection
open Finset
noncomputable section
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def total (p : ι → ℝ) := ∑ i, p i*(1-p i)
def dist (p q : ι → ℝ) := ∑ i, (q i-p i)^2

theorem loss (p : ι → ℝ) (w : Ω → ℝ) (q : Ω → ι → ℝ)
    (hw : ∑ j, w j=1) (hm : ∀ i, ∑ j, w j*q j i=p i) :
    ∑ j, w j*dist p (q j) = total p - ∑ j, w j*total (q j) := by
  unfold total dist
  simp_rw [mul_sum]
  rw [sum_comm (f:=fun j i => w j*(q j i-p i)^2),
      sum_comm (f:=fun j i => w j*(q j i*(1-q j i))), ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e (j : Ω) : w j*(q j i-p i)^2 =
      (1-2*p i)*(w j*q j i) + p i^2*w j - w j*(q j i*(1-q j i)) := by ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hw,hm]
  ring

def outside (b : Bool) (r : ℝ) := if b then r else 0

/-- One genuine terminal state with small displacement and central residual pair.
The trace at a leaf is calculated directly from its inclusion vector. -/
theorem select (p : ι → ℝ) (w : Ω → ℝ) (q : Ω → ι → ℝ) (far : Ω → Bool)
    (h0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j=1) (hm : ∀ i, ∑ j, w j*q j i=p i)
    (hb : ∀ j, 0 ≤ total (q j) ∧ total (q j) ≤ 1/2)
    (h : 0.155*(total p - ∑ j, w j*total (q j)) +
      0.00013*(∑ j, w j*outside (far j) (total (q j))) <
      0.000126*(∑ j, w j*total (q j))) :
    ∃ j, 0 < w j ∧ far j=false ∧ 0 < total (q j) ∧
          ∀ i, |q j i - p i| < 0.021 := by
  rw [← loss p w q hw hm,mul_sum,mul_sum,mul_sum,← sum_add_distrib] at h
  have ex : ∃ j, 0.155*(w j*dist p (q j)) +
        0.00013*(w j*outside (far j) (total (q j))) < 0.000126*(w j*total (q j)) := by
    by_contra! hh
    exact (not_lt_of_ge (sum_le_sum (fun j _ => hh j))) h
  obtain ⟨j,hj⟩ := ex
  have hn : 0 ≤ dist p (q j) := sum_nonneg (fun i _ => sq_nonneg _)
  have hp : 0 < w j := by
    apply lt_of_le_of_ne (h0 _)
    intro e
    rw [← e] at hj
    linarith
  have cmp : 0.155*dist p (q j)+0.00013*outside (far j) (total (q j)) <
        0.000126*total (q j) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  have hf : far j=false := by
    cases e : far j
    · rfl
    · simp [outside,e] at cmp
      linarith [(hb j).1]
  simp only [outside,hf,Bool.false_eq_true,if_false] at cmp
  refine ⟨j,hp,hf,by linarith,?_⟩
  intro i
  have he : (q j i-p i)^2 ≤ dist p (q j) :=
    single_le_sum (s:=univ) (f:=fun k => (q j k-p k)^2) (fun k _ => sq_nonneg _) (mem_univ i)
  rw [abs_lt]
  constructor <;> nlinarith [(hb j).2]

lemma small_sum (a : ι → ℝ) (hn : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 0.021)
    (ht : total a < 0.03) : ∑ i, a i < 0.031 := by
  have h : 0.979*(∑ i, a i) ≤ total a := by
    unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    nlinarith [hb i,hn i]
  linarith
#print axioms loss
#print axioms select
#print axioms small_sum
end
end Selection
