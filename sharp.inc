
def alpha (v y t : ℝ) := A v y t/B y
def eta (y t : ℝ) := (t-1)/(16*E y)
def delta (y t : ℝ) := H y t/(4*G y)

theorem certify (v y t : ℝ) (hv : 0 ≤ v) (hw : v ≤ 1)
    (hy : 0 ≤ y) (hu : 0 ≤ 4301/10000-y) (ht : 0 ≤ t) (hr : t^2=33) :
    0 ≤ mem (alpha v y t) (eta y t) (delta y t) (1+y) v ∧
    0 ≤ anc (alpha v y t) (eta y t) (delta y t) (1+y) v := by
  have hb : 0 < B y := by unfold B; positivity
  have he : 0 < E y := by unfold E; positivity
  have hg : 0 < G y := by unfold G; positivity
  have ha : A (1-v) y t = A v y t := by unfold A; ring
  have hm : 0 ≤ M v y t := by
    rcases le_total (1/2) v with h|h
    · have m := Mr_pos (2*v-1) y t (by norm_num;linarith) (by norm_num;linarith) hy hu ht hr
      rwa [show (1+(2*v-1))/2=v by ring] at m
    · have m := Ml_pos (1-2*v) y t (by norm_num;linarith) (by norm_num;linarith) hy hu ht hr
      rwa [show (1-(1-2*v))/2=v by ring] at m
  have hn : 0 ≤ N v y t := by
    have m := Ns_pos (2*v-1) y t (sq_nonneg _) (by nlinarith) hy hu ht hr
    rwa [show (1+(2*v-1))/2=v by ring] at m
  constructor
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 8*G y*(E y)^2*(B y)^2 by positivity)
    apply le_trans hm
    apply le_of_eq
    unfold M Dn J C mem num D c alpha eta delta
    field_simp
    ring
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 16*G y*(E y)^2*(B y)^3 by positivity)
    apply le_trans hn
    apply le_of_eq
    unfold N Dn J C anc num D c alpha eta delta
    rw [ha]
    field_simp
    ring

lemma adjustment (y t : ℝ) :
    let r := ((1+y)^2-1)/((1+y)^2+2)
    2*(1-delta y t)=2*t-10+13/10*r*(1-41/40*r) := by
  intro r
  have h : 0 < (1+y)^2+2 := by positivity
  unfold r delta H G
  field_simp
  ring

lemma comparison (F T Q R a r t : ℝ)
    (ht : Q ≤ T) (hq0 : 0 ≤ Q) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hm : 0 ≤ t) (h2 : t^2=33)
    (hq : 7*Q ≤ 16*a)
    (hf : F ≤ 4/3*(T-Q)+(2*t-10+13/10*r*(1-41/40*r))*Q)
    (hR : T+2*r*(1-41/40*r)*a ≤ R) : F ≤ (2*t-10)*R := by
  have h := (localize t hm h2).1
  have hk : 14891/10000 ≤ 2*t-10 := by linarith
  have hb := mul_le_mul_of_nonneg_left hq (show 0 ≤ r*(1-41/40*r) by nlinarith)
  have h1 : 0 ≤ R-T := by
    have hu : 0 ≤ a := by linarith
    have e := mul_nonneg (show 0 ≤ r*(1-41/40*r) by nlinarith) hu
    linarith
  have he := mul_le_mul_of_nonneg_right hk h1
  have hd := mul_le_mul_of_nonneg_right hk (show 0 ≤ T-Q by linarith)
  linarith

/-- The two competing singleton variances force the exact benchmark factor. -/
lemma barrier (p t R : ℝ) (_hp : 0 ≤ p) (hu : p ≤ 1/2)
    (ht : 0 ≤ t) (he : t^2=33)
    (hl : 4*p ≤ R*(1-p)) (hs : 1-3*p+4*p^2 ≤ R*(1-p)) : t-5 ≤ R := by
  have h := localize t ht he
  let q := (7-t)/8
  have eq : (t-5)*(1-q)=4*q := by unfold q; nlinarith
  have ef : 1-3*q+4*q^2=4*q := by unfold q; nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 1-p by linarith)
  rcases le_total p q with u|u
  · have hk : 0 ≤ (q-p)*(3-4*(p+q)-(t-5)) := by
      apply mul_nonneg (by linarith)
      unfold q at *
      linarith [h.1,h.2]
    linarith
  · have hk := mul_nonneg (show 0 ≤ p-q by linarith) (show 0 ≤ 4+(t-5) by linarith [h.1])
    linarith


lemma posterior (u L U : ℝ) (ht : 0 ≤ u) (htu : u ≤ L) (hl : 0 < L)
    (hl' : L ≤ 17/10) (hu : 0 ≤ U) (hu' : U ≤ 1+0.52*u+0.68*u^2) :
    (L-u)*U^2 ≤ L*(1+0.74*u)^2 := by
  have h : (1-0.29*u)*(1+0.52*u+0.68*u^2) ≤ 1+0.74*u := by
    have a : 0 ≤ 0.51-0.5292*u+0.1972*u^2 := by nlinarith [sq_nonneg (u-5292/3944)]
    nlinarith [mul_nonneg ht a]
  have hp : 0 ≤ 1-0.29*u := by linarith
  have g := (mul_le_mul_of_nonneg_left hu' hp).trans h
  have h2 : L-u ≤ L*(1-0.29*u)^2 := by
    nlinarith [mul_nonneg hl.le (sq_nonneg u)]
  have g2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp hu) g 2) hl.le
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg U)]

/-- Quantitative stability. D is the mean loss of inclusion trace, Q its remaining
    mean, W the mean trace of pairs outside the middle fifth, X the star term. -/
lemma stability (F A D Q W X : ℝ)
    (hd : 0 ≤ D) (hq : Q ≤ 1/2) (hw : 0 ≤ W) (hx : 0 ≤ X)
    (hf : F ≤ 4/3*D + 1.489126*Q + (1.30*16/7)*X - 0.00013*W)
    (ha : D+Q+2*X ≤ A) (bad : 1.489*A < F) :
    D+Q < 0.5005 ∧ A < 0.521 ∧ 0.155*D+0.00013*W < 0.000126*Q := by
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma pair_trace (p q : ℝ) (hp : |p-1/2| ≤ 0.121) (hq : |q-1/2| ≤ 0.121) :
    0.5005-(p*(1-p)+q*(1-q)) < 0.03 := by
  have h1 := (sq_le_sq.mpr (show |p-1/2| ≤ |(0.121:ℝ)| by rwa [abs_of_pos (by norm_num : (0:ℝ)<0.121)]))
  have h2 := (sq_le_sq.mpr (show |q-1/2| ≤ |(0.121:ℝ)| by rwa [abs_of_pos (by norm_num : (0:ℝ)<0.121)]))
  nlinarith

lemma contradiction (d e V A : ℝ) (hs : (d+e)^2 ≤ 1)
    (hd : (d-e)^2 ≤ 0.242^2) (hv : V ≤ 0.031^2)
    (ha : 15/16-(d^2+e^2-1/2*d*e+V) ≤ A) : 0.524 < A := by
  nlinarith

#print axioms posterior
#print axioms stability
#print axioms pair_trace
#print axioms contradiction
#print axioms certify
#print axioms adjustment
#print axioms comparison
#print axioms barrier

end
end Sharp
