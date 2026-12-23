import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.Pi

open Finset
noncomputable section
namespace Prior
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Cube (ι : Type) := ι → Bool
def bit (u : Cube ι) (j : ι) : ℝ := if u j then 1 else -1
def flip (j : ι) (u : Cube ι) : Cube ι := Function.update u j (!u j)
def L (a : ι → ℝ) (u : Cube ι) := ∑ j, a j * bit u j
def risk (p : ι → ℝ) (y : ι → Cube ι → ℝ) (a : ι → ℝ) (u : Cube ι) :=
  ∑ j, p j * (y j u - L a u)^2

lemma turn (a : ι → ℝ) (j : ι) (u : Cube ι) :
    L a (flip j u) = L a u - 2*a j*bit u j := by
  unfold L
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun k => a k * bit u k) (mem_univ j)]
  have e : ∑ k ∈ univ.erase j, a k * bit (flip j u) k =
      ∑ k ∈ univ.erase j, a k * bit u k := by
    apply sum_congr rfl
    intro i hi
    simp [bit,flip,(mem_erase.mp hi).1]
  rw [e]
  have he : bit (flip j u) j = -bit u j := by cases hu : u j <;> simp [bit,flip,hu]
  rw [he]
  ring

lemma pair_test (c : ι → ℝ) (j : ι) (f : Cube ι → ℝ) (hm : ∀ u, f (flip j u) = f u) :
    (Fintype.card (Cube ι) : ℝ) * (c j)^2 ≤ ∑ u, (f u-L c u)^2 := by
  have inv : Function.Involutive (flip j : Cube ι → Cube ι) := by
    intro u
    funext i
    by_cases e : i = j
    · subst i; simp [flip]
    · simp [flip,e]
  have eq := Equiv.sum_comp (show Cube ι ≃ Cube ι from ⟨flip j,flip j,inv,inv⟩)
       (fun u => (f u - L c u)^2)
  change (∑ u, (f (flip j u)-L c (flip j u))^2) = _ at eq
  have h (u : Cube ι) : 2 * c j^2 ≤ (f u-L c u)^2+(f (flip j u)-L c (flip j u))^2 := by
    rw [hm,turn]
    have he : (bit u j)^2 = 1 := by unfold bit; split <;> norm_num
    nlinarith [sq_nonneg (f u - L c u + c j * bit u j),
      congrArg (fun r : ℝ => c j ^2*r) he]
  have H := sum_le_sum (s:=univ) (fun u _ => h u)
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,eq] at H
  linarith

omit [DecidableEq ι] in
lemma move (a c p : ι → ℝ) (y : ι → Cube ι → ℝ) (u : Cube ι)
    (hp : ∑ j, p j = 1) (hu : ∑ j, p j * y j u = L a u) :
    risk p y a u + (L c u - L a u)^2 = risk p y c u := by
  unfold risk
  have h (j : ι) : p j * (y j u - L c u)^2 = p j * (y j u - L a u)^2 +
      2*(L a u-L c u)*(p j*y j u) + ((L c u)^2-(L a u)^2)*p j := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hp,hu]
  ring

theorem dual (a c p : ι → ℝ) (y : ι → Cube ι → ℝ) (R D : ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ j, p j = 1)
    (hu : ∀ u, ∑ j, p j * y j u = L a u)
    (hm : ∀ j u, y j (flip j u) = y j u)
    (hr : ∀ u, risk p y a u ≤ R)
    (hd : ∀ u, (L c u-L a u)^2 = D) :
    (∑ j, p j * (c j)^2) ≤ R+D := by
  have he (u : Cube ι) : risk p y c u ≤ R+D := by
    rw [← move a c p y u hp (hu u), hd]
    linarith [hr u]
  have h := sum_le_sum (s:=univ) (fun u _ => he u)
  rw [sum_const,nsmul_eq_mul,card_univ] at h
  unfold risk at h
  rw [sum_comm] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Cube ι))
  rw [mul_sum]
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_test c j (y j) (hm j)) (hn j)

#print axioms dual

def mass (l : ι) (s : ℝ) (j : ι) := if j=l then s else (1:ℝ)
def top (ι : Type) : Cube ι := fun _ => true
lemma diff (s t : ℝ) (l : ι) (u : Cube ι) :
    L (mass l t) u - L (mass l s) u = (t-s)*bit u l := by
  unfold L
  rw [← sum_sub_distrib, sum_eq_single l]
  · simp only [mass, if_true]
    ring
  · intro j _ hj; simp [mass,hj]
  · simp

theorem fixed_bound (l : ι) (s t R : ℝ) (p : ι → ℝ) (y : ι → Cube ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hp : ∑ j, p j = 1)
    (hu : ∀ u, ∑ j, p j * y j u = L (mass l s) u)
    (hm : ∀ j u, y j (flip j u) = y j u)
    (hr : ∀ u, risk p y (mass l s) u ≤ R)
    (hy : ∀ j, y j (top ι) ≤ ∑ i, mass l s i) :
    (1-p l)*(1-t^2)+2*s*t-s^2 ≤ R ∧
    8*s*t-4*t^2*(1-p l)-4*s^2 ≤ R := by
  let a := mass l s
  let W := ∑ i, a i
  let u := flip l (top ι)
  have wt : L a (top ι) = W := by simp [L,W,top,bit]
  have wu : L a u = W-2*s := by rw [turn, wt]; simp [a,mass,bit,top]
  have pl : p l * (W-y l u) = 0 := by
    have hz : (∑ j, p j * (W-y j (top ι))) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,hp,hu]
      change 1*W-L a (top ι)=0
      rw [wt,one_mul,sub_self]
    have hb := single_le_sum (s:=univ)
      (fun j _ => mul_nonneg (hn j) (sub_nonneg.mpr (hy j))) (mem_univ l)
    unfold u
    rw [hm]
    change p l*(W-y l (top ι)) ≤ ∑ j, p j*(W-y j (top ι)) at hb
    exact le_antisymm (hb.trans hz.le) (mul_nonneg (hn l) (sub_nonneg.mpr (hy l)))
  constructor
  · have hd (v : Cube ι) : (L (mass l t) v - L (mass l s) v)^2 = (t-s)^2 := by
      rw [diff, mul_pow]
      unfold bit
      split <;> ring
    have h := dual (mass l s) (mass l t) p y R _ hn hp hu hm hr hd
    have e : (∑ j, p j * (mass l t j)^2) = 1+p l*(t^2-1) := by
      have he (j : ι) : p j*(mass l t j)^2 = p j + if j=l then p j*(t^2-1) else 0 := by
        by_cases h : j=l <;> simp [mass,h]
        ring
      simp_rw [he]
      rw [sum_add_distrib,hp]
      simp
    linarith
  · have pt (i : ι) : 4*t*(p i * (W-y i u)) - (if i=l then 0 else 4*t^2*p i) ≤
          p i*(y i u-W)^2 := by
      by_cases h : i=l
      · subst i; rw [if_pos rfl,pl,mul_zero,sub_zero]
        exact mul_nonneg (hn l) (sq_nonneg _)
      · rw [if_neg h]
        linarith [mul_nonneg (hn i) (sq_nonneg (y i u-W+2*t))]
    have ht := sum_le_sum (s:=univ) (fun j _ => pt j)
    have ht1 : (∑ i, p i*(W-y i u))=2*s := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,hp,hu]
      change 1*W-L a u=2*s
      rw [wu];ring
    have ht2 : (∑ i, if i=l then 0 else 4*t^2*p i)=4*t^2*(1-p l) := by
      have e (i : ι) : (if i=l then 0 else 4*t^2*p i)=4*t^2*p i-(if i=l then 4*t^2*p i else 0) := by
        by_cases h : i=l <;> simp [h]
      simp_rw [e]
      rw [sum_sub_distrib,← mul_sum,hp]
      simp
      ring
    rw [sum_sub_distrib,← mul_sum,ht1,ht2] at ht
    have pt2 (i : ι) : p i*(y i u-W)^2 = p i*(y i u-L a u)^2 +
        4*s*(p i*(W-y i u))-4*s^2*p i := by rw [wu]; ring
    simp_rw [pt2] at ht
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,ht1,hp] at ht
    have hub : (∑ i, p i*(y i u-L a u)^2) ≤ R := hr u
    linarith

theorem combine (q s t R : ℝ) (hq : 0 ≤ q) (ht : 3*t^2 ≤ 1)
    (a : q*(1-t^2)+2*s*t-s^2 ≤ R) (b : 8*s*t-4*t^2*q-4*s^2 ≤ R) :
    4*s*t-2*s^2 ≤ R := by
  linarith [mul_le_mul_of_nonneg_left ht hq]

#print axioms fixed_bound
#print axioms combine

/- Terminal mass may depend on all visible bits. Unseen bits can be flipped. -/
lemma remove_one (j : ι) (c : ι → ℝ) (p f : Cube ι → ℝ)
    (hp : ∀ u, p (flip j u) = p u) (hf : ∀ u, f (flip j u) = f u) :
    (∑ u, p u * (f u-L c u)^2) =
      (∑ u, p u * (f u-L (Function.update c j 0) u)^2) + (∑ u, p u)*c j^2 := by
  have inv : Function.Involutive (flip j : Cube ι → Cube ι) := by
    intro u
    funext i
    by_cases e : i = j
    · subst i; simp [flip]
    · simp [flip,e]
  have eq := Equiv.sum_comp (show Cube ι ≃ Cube ι from ⟨flip j,flip j,inv,inv⟩)
       (fun u => p u * (f u - L c u)^2)
  change (∑ u, p (flip j u)*(f (flip j u)-L c (flip j u))^2) = _ at eq
  have aux (u : Cube ι) : L (Function.update c j 0) u=L c u-c j*bit u j := by
    have h : L c u - L (Function.update c j 0) u = c j * bit u j := by
      unfold L
      rw [← sum_sub_distrib,sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    linarith
  have h (u : Cube ι) : p u*(f u-L c u)^2 + p (flip j u)*(f (flip j u)-L c (flip j u))^2 =
      2*(p u*(f u-L (Function.update c j 0) u)^2) + 2*(p u*c j^2) := by
    rw [hp,hf,turn,aux]
    have he : (bit u j)^2 = 1 := by unfold bit; split <;> norm_num
    linear_combination 2*p u*c j^2*he
  have H := sum_congr (s₁:=univ) rfl (fun u _ => h u)
  rw [sum_add_distrib,eq,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul] at H
  linarith

theorem hidden (S : Finset ι) (c : ι → ℝ) (p f : Cube ι → ℝ)
    (hp : ∀ j ∈ S, ∀ u, p (flip j u) = p u)
    (hf : ∀ j ∈ S, ∀ u, f (flip j u) = f u) :
    (∑ u, p u * (f u-L c u)^2) =
      (∑ u, p u * (f u-L (fun i => if i ∈ S then 0 else c i) u)^2) +
      (∑ u, p u)*(∑ j ∈ S, c j^2) := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j S hj ih =>
    rw [remove_one j c p f (hp _ (mem_insert_self _ _)) (hf _ (mem_insert_self _ _)),
        ih (Function.update c j 0) (fun i hi => hp _ (mem_insert_of_mem hi))
           (fun i hi => hf _ (mem_insert_of_mem hi)), sum_insert hj]
    have e : (fun i => if i ∈ S then 0 else Function.update c j 0 i) =
        (fun i => if i ∈ insert j S then 0 else c i) := by
      funext i
      by_cases h : i=j
      · subst i; simp
      · simp [h]
    have z : ∑ i ∈ S, (Function.update c j 0 i)^2 = ∑ i ∈ S, c i^2 := by
      apply sum_congr rfl
      intro i hi
      simp [show i ≠ j from fun eq => hj (eq ▸ hi)]
    rw [e,z]
    ring

lemma orth (a c : ι → ℝ) :
    ∑ u, (L c u-L a u)^2 = (Fintype.card (Cube ι) : ℝ) * ∑ j, (c j-a j)^2 := by
  have h := hidden univ (fun j => c j-a j) (fun _ => 1) (fun _ => 0)
    (by intros; rfl) (by intros; rfl)
  have diff' (u : Cube ι) : L (fun j => c j-a j) u = L c u-L a u := by
    simp [L,sub_mul,sum_sub_distrib]
  simp only [diff',one_mul,zero_sub,neg_sq] at h
  have ez : ∀ u : Cube ι, L (fun i => if i ∈ univ then 0 else (c i-a i)) u = 0 := by
    intro u; simp [L]
  simpa only [ez,sq,zero_mul,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,card_univ,mul_one] using h

theorem adaptive {α : Type} [Fintype α] (a c : ι → ℝ)
    (S : α → Finset ι) (p y : α → Cube ι → ℝ) (R B : ℝ)
    (hn : ∀ t u, 0 ≤ p t u) (hp : ∀ u, ∑ t, p t u = 1)
    (hu : ∀ u, ∑ t, p t u * y t u = L a u)
    (hm : ∀ t j, j ∈ S t → ∀ u, p t (flip j u) = p t u)
    (hy : ∀ t j, j ∈ S t → ∀ u, y t (flip j u) = y t u)
    (hb : ∀ t, B ≤ ∑ j ∈ S t, c j^2)
    (hr : ∀ u, ∑ t, p t u * (y t u-L a u)^2 ≤ R) :
    B - (∑ j, (c j-a j)^2) ≤ R := by
  have lo (t : α) : (∑ u, p t u)*B ≤ ∑ u, p t u*(y t u-L c u)^2 := by
    rw [hidden (S t) c _ _ (hm t) (hy t)]
    have h := mul_le_mul_of_nonneg_left (hb t) (sum_nonneg (s:=univ) (fun u _ => hn t u))
    exact le_add_of_nonneg_of_le (sum_nonneg (fun u _ => mul_nonneg (hn t u) (sq_nonneg _))) h
  have up (u : Cube ι) : ∑ t, p t u*(y t u-L c u)^2 ≤ R+(L c u-L a u)^2 := by
    have h (t : α) : p t u*(y t u-L c u)^2 = p t u*(y t u-L a u)^2 +
        2*(L a u-L c u)*(p t u*y t u) + ((L c u)^2-(L a u)^2)*p t u := by ring
    simp_rw [h]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hp,hu]
    linarith [hr u]
  have h₁ := sum_le_sum (s:=univ) (fun t _ => lo t)
  have h₂ := sum_le_sum (s:=univ) (fun u _ => up u)
  rw [← sum_mul,sum_comm] at h₁
  simp_rw [hp] at h₁
  rw [sum_const,nsmul_eq_mul,card_univ,mul_one] at h₁
  rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,orth] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Cube ι))
  linarith

#print axioms hidden
#print axioms adaptive
end Prior
end


/- All outputs and risks are in unnormalised sign units. -/
namespace LastRead
noncomputable section

def clip (v : ℝ) := max (-1/2) (min (1/2) v)
def odds (v : ℝ) := 1 / (1 - |clip v|)
def chance (s v : ℝ) := s * odds v / (1 + s * odds v)
def light (s v x : ℝ) := clip v + (1 - |clip v| + s) * x
def heavy (s v h : ℝ) := h + s * odds v * (h - clip v)
def mix (q l r : ℝ) := q*l+(1-q)*r
def risk (s v h x : ℝ) :=
  mix (chance s v) ((light s v x - (h+s*x))^2) ((heavy s v h - (h+s*x))^2)

lemma clipped (v : ℝ) : |clip v| ≤ 1/2 := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_of_le_left (by norm_num)
  · exact max_le (by norm_num) (min_le_left _ _)

lemma facts (v : ℝ) : 0 < odds v ∧ odds v ≤ 2 ∧ odds v * (1 - |clip v|) = 1 := by
  have hp : 0 < 1 - |clip v| := by linarith [clipped v]
  unfold odds
  exact ⟨by positivity, (div_le_iff₀ hp).2 (by linarith [clipped v]), one_div_mul_cancel hp.ne'⟩

lemma bounded (s v h x k : ℝ) (hk : 4 ≤ k) (hs1 : s ≤ 1) (hv1 : |v| ≤ 1) (hs : 0 < s) (hh : |h| ≤ 1) (hx : |x| ≤ 1) :
    0 < chance s v ∧ chance s v < 1 ∧ |light s v x| ≤ 1+s ∧ |k*v + heavy s v h| ≤ k+1+s := by
  obtain ⟨ht,_,_⟩ := facts v
  have hp : 0 < 1+s*odds v := by positivity
  have hv := clipped v
  refine ⟨by unfold chance; positivity, (div_lt_one hp).2 (by linarith), ?_, ?_⟩
  · unfold light
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (show 0 < 1 - |clip v| + s by linarith)]
    nlinarith
  · obtain ⟨hl,hu⟩ := abs_le.mp hh
    obtain ⟨vl,vu⟩ := abs_le.mp hv1
    obtain ⟨al,au⟩ := abs_le.mp hv
    have hv2 : s * odds v ≤ 2 := by nlinarith [(facts v).2.1]
    have ht2 := (facts v).2.1
    have hso : 0 < s * odds v := by positivity
    unfold heavy
    rw [abs_le]
    constructor
    · by_cases h0 : v ≤ -1/2
      · have ha : clip v = -1/2 := max_eq_left (le_trans (min_le_right _ _) h0)
        rw [ha]
        nlinarith [mul_le_mul_of_nonneg_left ht2 hs.le]
      · nlinarith [mul_le_mul_of_nonneg_left ht2 hs.le,
           mul_le_mul_of_nonneg_left (show -(3/2) ≤ h - clip v by linarith) hso.le]
    · by_cases h0 : 1/2 ≤ v
      · have ha : clip v = 1/2 := by unfold clip; rw [min_eq_left h0, max_eq_right (by norm_num)]
        rw [ha]
        nlinarith [mul_le_mul_of_nonneg_left ht2 hs.le]
      · nlinarith [mul_le_mul_of_nonneg_left ht2 hs.le,
           mul_le_mul_of_nonneg_left (show h - clip v ≤ 3/2 by linarith) hso.le]

lemma exact_mix (s v h x : ℝ) (hs : 0 < s) :
    mix (chance s v) (light s v x) (heavy s v h) = h + s*x ∧
    risk s v h x = s * (odds v * (clip v-h)^2 + 2*(clip v-h)*x + (1-|clip v|)*x^2) := by
  have ht := (facts v).1
  have he := (facts v).2.2
  have hp : 0 < 1+s*odds v := by positivity
  unfold risk mix chance light heavy
  constructor
  · field_simp
    linear_combination s*x*he
  · field_simp
    linear_combination (2*s*x*(clip v-h) + s*(1-|clip v|)*x^2 - s^2*x^2)*he

def slope (v : ℝ) := odds v * clip v

lemma slope_lip (v w : ℝ) : |slope v - slope w| ≤ 4*|v-w| := by
  have hc : |clip v - clip w| ≤ |v-w| := by
    have h1 := le_abs_self (v-w)
    have h2 := neg_le_abs (v-w)
    have h3 := abs_nonneg (v-w)
    unfold clip
    rw [abs_le]
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  let a := clip v
  let b := clip w
  have ha : |a| ≤ 1/2 := clipped v
  have hb : |b| ≤ 1/2 := clipped w
  have aux : |odds v - odds w| ≤ 4 * |v-w| := by
    have he : odds v - odds w = odds v * odds w * (|a|-|b|) := by
      dsimp [a,b]
      linear_combination odds w*(facts v).2.2 - odds v*(facts w).2.2
    rw [he,abs_mul,abs_mul,abs_of_pos (facts v).1,abs_of_pos (facts w).1]
    have hu : odds v * odds w ≤ 4 := by
      nlinarith [(facts v).2.1,(facts w).2.1,(facts v).1]
    exact mul_le_mul hu ((abs_abs_sub_abs_le a b).trans hc) (abs_nonneg _) (by norm_num)
  have he : slope v - slope w = odds v * (a-b) + (odds v-odds w)*b := by
    unfold slope
    dsimp [a,b]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (facts v).1]
  linarith [mul_le_mul (facts v).2.1 hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
            mul_le_mul aux hb (abs_nonneg _) (by positivity)]

lemma local_risk (s v h x : ℝ) (hs : 0 < s) (hh : |h| ≤ 1) (hx : |x| ≤ 1) :
    risk s v h x ≤ s*(2+2*(slope v+x)*(v-h)) := by
  rw [(exact_mix s v h x hs).2]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hx2 : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
  have hh2 : h^2 ≤ 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hclip : (slope v+x)*(clip v-v) ≤ 0 := by
    obtain ⟨hxl,hxu⟩ := abs_le.mp hx
    unfold slope odds
    rcases le_total v (-1/2) with h0|h0
    · rw [show clip v = -1/2 from max_eq_left (le_trans (min_le_right _ _) h0)]
      norm_num
      nlinarith
    rcases le_total (1/2) v with h1|h1
    · rw [show clip v = 1/2 by unfold clip; rw [min_eq_left h1,max_eq_right (by norm_num)]]
      norm_num
      nlinarith
    rw [show clip v = v by unfold clip; rw [min_eq_right h1,max_eq_right h0]]
    simp
  have key : odds v*(1-(clip v)^2) = 1 + |clip v| := by
    rw [← sq_abs (clip v)]
    linear_combination (1+|clip v|)*(facts v).2.2
  unfold slope at *
  linarith [mul_le_mul_of_nonneg_left hh2 (facts v).1.le,
    mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 1-|clip v| by linarith [clipped v])]

lemma compare (s b v m h x : ℝ) (hs : 0 < s) (hb : 0 < b) (hv : |v| ≤ 1)
    (hh : |h| ≤ 1) (hx : |x| ≤ 1) (he : b*(v-m)=v-h) :
    risk s v h x ≤ s*(2+32/b)+2*s*(slope m+x)*(v-h) := by
  have h2 := (abs_sub v h).trans (add_le_add hv hh)
  have h1 : b*|v-m| ≤ 2 := by
    rw [← abs_of_pos hb, ← abs_mul, he]
    linarith
  have hu : |slope v - slope m| ≤ 8/b := by
    apply (le_div_iff₀ hb).2
    nlinarith [slope_lip v m]
  have hprod : (slope v - slope m)*(v-h) ≤ 16/b := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul hu h2 (abs_nonneg _) (by positivity)).trans
    apply le_of_eq
    ring
  apply (local_risk s v h x hs hh hx).trans
  rw [show (32:ℝ)/b = 2*(16/b) by ring]
  linarith [mul_le_mul_of_nonneg_left hprod hs.le]

open Finset
theorem feedback_bound {ι : Type} [Fintype ι] (h : ι → ℝ) (s x : ℝ)
    (hb : 5 ≤ (Fintype.card ι : ℝ)) (hs : 0 < s) (hs1 : s ≤ 1)
    (hh : ∀ i, |h i| ≤ 1) (hx : |x| ≤ 1) :
    let b : ℝ := Fintype.card ι
    let S := ∑ i, h i
    let v := fun i => (S-h i)/(b-1)
    (∀ i, 0 < chance s (v i) ∧ chance s (v i) < 1 ∧
      |S-h i+light s (v i) x| ≤ b+s ∧ |S-h i+heavy s (v i) (h i)| ≤ b+s ∧
      mix (chance s (v i)) (S-h i+light s (v i) x) (S-h i+heavy s (v i) (h i)) = S+s*x) ∧
    (∑ i, risk s (v i) (h i) x)/b ≤ s*(2+32/b) := by
  classical
  intro b S v
  have hb' : 5 ≤ b := hb
  have bp : 0 < b := by linarith
  have kp : 0 < b-1 := by linarith
  have hv (i : ι) : |v i| ≤ 1 := by
    unfold v
    rw [abs_div,abs_of_pos kp,div_le_iff₀ kp, one_mul]
    have hu := abs_sum_le_sum_abs h (univ.erase i)
    have hu1 := sum_le_sum (s := univ.erase i) (fun j _ => hh j)
    have nn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub nn,Nat.cast_one] at hu1
    rw [sum_erase_eq_sub (mem_univ i)] at hu
    exact hu.trans hu1
  have ve (i : ι) : (b-1)*v i=S-h i := mul_div_cancel₀ _ kp.ne'
  constructor
  · intro i
    obtain ⟨p,q,l,r⟩ := bounded s (v i) (h i) x (b-1) (by linarith) hs1 (hv i) hs (hh i) hx
    refine ⟨p,q,?_,?_,?_⟩
    · apply (abs_add_le _ _).trans
      rw [← ve i,abs_mul,abs_of_pos kp]
      nlinarith [hv i]
    · rw [ve i] at r
      linarith
    · have e := (exact_mix s (v i) (h i) x hs).1
      unfold mix at *
      linear_combination e
  · have eq : ∑ i, (v i - h i) = 0 := by
      apply mul_left_cancel₀ kp.ne'
      rw [mul_zero,mul_sum]
      calc
        _ = ∑ i, (S-b*h i) := sum_congr rfl (fun i _ => by linarith [ve i])
        _ = 0 := by rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]; change b*S-b*S=0; ring
    apply (div_le_iff₀ bp).2
    apply (sum_le_sum (s:=univ) (fun i _ => compare s b (v i) (S/b) (h i) x hs bp (hv i)
      (hh i) hx (by have e := ve i; field_simp; linarith))).trans
    rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,← mul_sum,eq]
    change b*_+_*0 ≤ _*b
    exact le_of_eq (by ring)

#print axioms feedback_bound
end
end LastRead

namespace Comparison
open Prior LastRead Finset
noncomputable section

/-- Fixed tables use the missing index as their row index. 'none' denotes the light item.
    Feedback reads all heavy entries except a uniform i before the last binary choice. -/
theorem separation {ι : Type} [Fintype ι] [DecidableEq ι]
    (s t C R : ℝ) (p : Option ι → ℝ) (y : Option ι → Cube (Option ι) → ℝ)
    (hb : 5 ≤ (Fintype.card ι : ℝ)) (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 3*t^2 ≤ 1) (hc : 0 ≤ C)
    (gap : C*(2+32/(Fintype.card ι : ℝ)) < 4*t-2*s)
    (hn : ∀ j, 0 ≤ p j) (hp : ∑ j, p j = 1)
    (hu : ∀ u, ∑ j, p j*y j u = L (mass none s) u)
    (hm : ∀ j u, y j (flip j u) = y j u)
    (hr : ∀ u, Prior.risk p y (mass none s) u ≤ R)
    (hy : ∀ j, y j (top _) ≤ ∑ i : Option ι, mass none s i) :
    C*(s*(2+32/(Fintype.card ι : ℝ))) < 4*s*t-2*s^2 ∧ 4*s*t-2*s^2 ≤ R ∧
    ∀ (h : ι → ℝ) (x : ℝ), (∀ i, |h i| ≤ 1) → |x| ≤ 1 →
    let b : ℝ := Fintype.card ι
    let S := ∑ i, h i
    let v := fun i => (S-h i)/(b-1)
    (∀ i, 0 < chance s (v i) ∧ chance s (v i) < 1 ∧
      |S-h i+light s (v i) x| ≤ b+s ∧ |S-h i+heavy s (v i) (h i)| ≤ b+s ∧
      mix (chance s (v i)) (S-h i+light s (v i) x) (S-h i+heavy s (v i) (h i)) = S+s*x) ∧
    (∑ i, LastRead.risk s (v i) (h i) x)/b ≤ s*(2+32/b) ∧
    C*((∑ i, LastRead.risk s (v i) (h i) x)/b) < R := by
  have hq : 0 ≤ 1-p none := by
    have e := single_le_sum (s:=univ) (fun i _ => hn i) (mem_univ none)
    linarith
  have ⟨h₁,h₂⟩ := fixed_bound none s t R p y hn hp hu hm hr hy
  have hf := combine _ _ _ _ hq ht h₁ h₂
  have hgap : C*(s*(2+32/(Fintype.card ι : ℝ))) < 4*s*t-2*s^2 := by
    linarith [mul_lt_mul_of_pos_left gap hs]
  refine ⟨hgap,hf,?_⟩
  intro h x hh hx
  have ⟨bnd,up⟩ := feedback_bound h s x hb hs hs1 hh hx
  exact ⟨bnd,up,lt_of_le_of_lt (mul_le_mul_of_nonneg_left up hc) (hgap.trans_le hf)⟩

theorem finite_parameters :
    3*(57735/100000:ℝ)^2 ≤ 1 ∧
    (1135/1000:ℝ)*(2+32/1000) < 4*(57735/100000)-2*(1/1000) := by norm_num

/-- Opposite-pair test. Variance lower bound at a leaf after conditioning on either sign. -/
theorem correlated (ρ t p : ℝ) (ht : (1-ρ)*t=1) :
    t^2*(1-ρ^2) - ((t-p)^2+(t-1+p)^2-2*ρ*(t-p)*(t-1+p))
        = (1+ρ)*(2*p*(1-p)) := by
  linear_combination -((1-ρ)*t-1)*ht

theorem two_signs (ρ t y : ℝ) :
    t^2*(1-ρ^2) ≤ ((1-ρ)/2)*(y-t)^2+((1+ρ)/2)*(y+t)^2 := by
  nlinarith [sq_nonneg (y+t*ρ)]

#print axioms separation
#print axioms finite_parameters
#print axioms correlated
#print axioms two_signs
end
end Comparison

/- Weighted two-sign test for one omission. The density is relative to the
   uniform distribution on the entire sign cube. -/
namespace PairPrior
noncomputable section
open Prior Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def density (i j : ι) (ρ : ℝ) (x : Cube ι) := 1-ρ*bit x i*bit x j

lemma flip_sum (i : ι) (f : Cube ι → ℝ) : ∑ x, f (Prior.flip i x) = ∑ x, f x := by
  have inv : Function.Involutive (Prior.flip i : Cube ι → Cube ι) := by
    intro u
    funext k
    by_cases e : k=i
    · subst k; simp [Prior.flip]
    · simp [Prior.flip,e]
  exact Equiv.sum_comp (show Cube ι ≃ Cube ι from ⟨Prior.flip i,Prior.flip i,inv,inv⟩) f

lemma mass_sum (i j : ι) (ρ : ℝ) (hij : i ≠ j) :
    ∑ x, density i j ρ x = (Fintype.card (Cube ι) : ℝ) := by
  have h (x : Cube ι) : density i j ρ x + density i j ρ (Prior.flip i x) = 2 := by
    cases h : x i <;> cases e : x j <;> simp [density,bit,Prior.flip,h,e,hij.symm] <;> ring
  have e := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,flip_sum,sum_const,card_univ,nsmul_eq_mul] at e
  linarith

lemma mixed (i j : ι) (a c : ι → ℝ) (hij : i ≠ j) :
    ∑ x, bit x i*bit x j*(L c x - L a x)^2 =
    (Fintype.card (Cube ι) : ℝ) * (2*(c i-a i)*(c j-a j)) := by
  let f := fun x => bit x i*bit x j*(L c x - L a x)^2
  have h (x : Cube ι) :
      f x + f (Prior.flip i x) + f (Prior.flip j x) + f (Prior.flip i (Prior.flip j x)) =
      8*(c i-a i)*(c j-a j) := by
    unfold f
    simp only [turn]
    cases hi : x i <;> cases hj : x j <;>
      simp [bit,Prior.flip,hi,hj,hij,hij.symm] <;> ring
  have e := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,flip_sum,flip_sum,
      flip_sum j (fun x => f (Prior.flip i x)),flip_sum,sum_const,card_univ,nsmul_eq_mul] at e
  change ∑ x, f x = _
  linarith

lemma discrepancy (i j : ι) (ρ : ℝ) (a c : ι → ℝ) (hij : i ≠ j) :
    ∑ x, density i j ρ x*(L c x - L a x)^2 =
    (Fintype.card (Cube ι) : ℝ) * ((∑ k, (c k-a k)^2)-2*ρ*(c i-a i)*(c j-a j)) := by
  have h (x : Cube ι) : density i j ρ x*(L c x-L a x)^2 =
      (L c x-L a x)^2-ρ*(bit x i*bit x j*(L c x-L a x)^2) := by unfold density; ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,orth,mixed _ _ _ _ hij]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma nonneg (i j : ι) (ρ : ℝ) (hr : |ρ| ≤ 1) (x : Cube ι) :
    0 ≤ density i j ρ x := by
  have h := abs_le.mp hr
  unfold density bit
  split <;> split <;> linarith

omit [Fintype ι] in
lemma flips (i j k : ι) (ρ : ℝ) (x : Cube ι) (hij : i ≠ j) (h : k=i ∨ k=j) :
    density i j ρ (Prior.flip k x) = 2-density i j ρ x := by
  rcases h with h|h <;> subst k <;> unfold density <;> cases hi : x i <;> cases hj : x j <;>
    simp [bit,Prior.flip,hi,hj,hij,hij.symm] <;> ring

lemma cell (i j k : ι) (ρ B : ℝ) (c : ι → ℝ) (hij : i ≠ j) (hr : |ρ| ≤ 1)
    (hb : B ≤ if k=i ∨ k=j then c k^2*(1-ρ^2) else c k^2)
    (x : Cube ι) (y : ℝ) :
    (density i j ρ x + density i j ρ (Prior.flip k x))*B ≤
      density i j ρ x*(y-L c x)^2 + density i j ρ (Prior.flip k x)*(y-L c (Prior.flip k x))^2 := by
  rw [turn]
  by_cases h : k=i ∨ k=j
  · rw [if_pos h] at hb
    rw [flips i j k ρ x hij h]
    have h1 : (bit x k)^2=1 := by unfold bit; split <;> norm_num
    have h2 : (density i j ρ x-1)^2=ρ^2 := by
      unfold density bit; split <;> split <;> ring
    generalize density i j ρ x = w at *
    have e : w*(y-L c x)^2+(2-w)*(y-(L c x-2*c k*bit x k))^2 =
        2*(y-L c x+(2-w)*c k*bit x k)^2 + 2*c k^2*(1-ρ^2) := by
      linear_combination 2*w*(2-w)*c k^2*h1 - 2*c k^2*h2
    rw [e]
    nlinarith only [hb,sq_nonneg (y-L c x+(2-w)*c k*bit x k)]
  · rw [if_neg h] at hb
    have he : density i j ρ (Prior.flip k x) = density i j ρ x := by
      simp [density,bit,Prior.flip,Ne.symm (not_or.mp h).1,Ne.symm (not_or.mp h).2]
    rw [he,add_mul,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nonneg _ _ _ hr _)
    have hh := sq_nonneg (y-L c x+c k*bit x k)
    cases hk : x k <;> simp [bit,hk] at hh ⊢ <;> nlinarith

/-- A one-omission table can change the distribution of the missed index
    with the input. Only the missed bit must leave each row unchanged.
    The lower bound includes the discrepancy on *all* other coordinates. -/
theorem bound (i j : ι) (ρ B R : ℝ) (a c : ι → ℝ) (p y : ι → Cube ι → ℝ)
    (hij : i ≠ j) (hr : |ρ| ≤ 1)
    (hb : ∀ k, B ≤ if k=i ∨ k=j then c k^2*(1-ρ^2) else c k^2)
    (hn : ∀ k x, 0 ≤ p k x) (hp : ∀ x, ∑ k, p k x = 1)
    (hu : ∀ x, ∑ k, p k x * y k x = L a x)
    (hm : ∀ k x, p k (Prior.flip k x) = p k x)
    (hy : ∀ k x, y k (Prior.flip k x) = y k x)
    (ht : ∀ x, ∑ k, p k x * (y k x - L a x)^2 ≤ R) :
    B - ((∑ k, (c k-a k)^2) - 2*ρ*(c i-a i)*(c j-a j)) ≤ R := by
  let w := density i j ρ
  let g (k : ι) (x : Cube ι) := w x * (p k x * (y k x - L c x)^2)
  let f (k : ι) (x : Cube ι) := w x * (p k x * B)
  have lo (k : ι) : (∑ x, f k x) ≤ ∑ x, g k x := by
    have e (x : Cube ι) : f k x+f k (Prior.flip k x) ≤ g k x+g k (Prior.flip k x) := by
      unfold f g w
      rw [hm,hy]
      linarith only [mul_le_mul_of_nonneg_left (cell i j k ρ B c hij hr (hb k) x (y k x)) (hn k x)]
    have h := sum_le_sum (s:=univ) (fun x _ => e x)
    rw [sum_add_distrib,flip_sum,sum_add_distrib,flip_sum] at h
    linarith
  have hi (x : Cube ι) : (∑ k, g k x) ≤ w x*R+w x*(L c x-L a x)^2 := by
    unfold g
    rw [← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nonneg i j ρ hr x)
    have e := move a c (fun k => p k x) y x (hp x) (hu x)
    unfold risk at e
    linarith [ht x]
  have h := sum_le_sum (s:=univ) (fun k _ => lo k)
  rw [sum_comm, sum_comm (f:=g)] at h
  have eq (x : Cube ι) : ∑ k, f k x = w x * B := by
    unfold f
    rw [← mul_sum,← sum_mul,hp,one_mul]
  have e := h.trans (sum_le_sum (fun x _ => hi x))
  simp_rw [eq] at e
  unfold w at e
  rw [← sum_mul,sum_add_distrib,← sum_mul,mass_sum i j ρ hij,discrepancy i j ρ a c hij] at e
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Cube ι))
  linarith only [e]

lemma split_sum (i j : ι) (c a : ι → ℝ) (hij : i ≠ j) :
    ∑ k, (c k - a k)^2 = (c i-a i)^2+(c j-a j)^2+
      ∑ k ∈ (univ.erase i).erase j, (c k-a k)^2 := by
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),add_assoc]

/-- Lemma 9 on the grouped instance. -/
theorem opposite (i j : ι) (ρ t R : ℝ) (a : ι → ℝ) (p y : ι → Cube ι → ℝ)
    (hij : i ≠ j) (hr : |ρ| ≤ 1) (hmul : (1-ρ)*t=1) (hs : a j = 1-a i)
    (hz : ∀ k, k ≠ i → k ≠ j → t^2*(1-ρ^2) ≤ a k^2)
    (hn : ∀ k x, 0 ≤ p k x) (hp : ∀ x, ∑ k, p k x = 1)
    (hu : ∀ x, ∑ k, p k x * y k x = L a x)
    (hm : ∀ k x, p k (Prior.flip k x) = p k x)
    (hy : ∀ k x, y k (Prior.flip k x) = y k x)
    (ht : ∀ x, ∑ k, p k x * (y k x - L a x)^2 ≤ R) :
    (1+ρ)*(2*a i*(1-a i)) ≤ R := by
  let c := fun k => if k=i ∨ k=j then t else a k
  have hb (k : ι) : t^2*(1-ρ^2) ≤ if k=i ∨ k=j then c k^2*(1-ρ^2) else c k^2 := by
    unfold c
    split
    · exact le_rfl
    · rename_i g
      exact hz k (not_or.mp g).1 (not_or.mp g).2
  have e := bound i j ρ _ R a c p y hij hr hb hn hp hu hm hy ht
  have rest : (∑ k ∈ (univ.erase i).erase j, (c k-a k)^2) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [c,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  rw [split_sum i j c a hij,rest,show c i=t by simp [c],show c j=t by simp [c],hs] at e
  linarith only [e, Comparison.correlated ρ t (a i) hmul]

/-- Final lower bound of Section 4.8 for any grouped one-omission table. -/
theorem stable (i j : ι) (R : ℝ) (a c : ι → ℝ) (p y : ι → Cube ι → ℝ)
    (hij : i ≠ j) (hi : c i=1) (hj : c j=1) (hz : ∀ k, 1 ≤ c k)
    (hs : (2 - a i - a j)^2 ≤ 1) (hd : (a i - a j)^2 ≤ 0.242^2)
    (hv : ∑ k ∈ (univ.erase i).erase j, (c k-a k)^2 ≤ 0.031^2)
    (hn : ∀ k x, 0 ≤ p k x) (hp : ∀ x, ∑ k, p k x = 1)
    (hu : ∀ x, ∑ k, p k x * y k x = L a x)
    (hm : ∀ k x, p k (Prior.flip k x) = p k x)
    (hy : ∀ k x, y k (Prior.flip k x) = y k x)
    (ht : ∀ x, ∑ k, p k x * (y k x - L a x)^2 ≤ R) :
    0.524 < R := by
  have hb (k : ι) : 15/16 ≤ if k=i ∨ k=j then c k^2*(1-(1/4)^2) else c k^2 := by
    split <;> nlinarith [hz k]
  have e := bound i j (1/4) (15/16) R a c p y hij (by norm_num) hb hn hp hu hm hy ht
  rw [split_sum i j c a hij,hi,hj] at e
  linarith only [e,hv,hs,hd]

#print axioms opposite
#print axioms stable
#print axioms discrepancy
#print axioms bound
end
end PairPrior

