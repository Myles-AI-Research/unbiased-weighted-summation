
/-- Coefficient variance for a member, including the zero when only its partner is read. -/
lemma member_variance (a k z v d : ℝ) (hv : 0<v) (hu : v<1)
    (ha : 0<a) (hb : a≤1) (cert : 0 ≤ mem a k d z v) :
    let P := v*(1-v)
    let r := a*P
    let w := (v-r*c z k v)/(v-r/2)
    r*c z k v + (v-r/2)*w = v ∧
    r*(c z k v)^2+(v-r/2)*w^2-v^2 ≤ (1-d)*P := by
  intro P r w
  have hp : 0 < P := mul_pos hv (by linarith)
  have hd : 0 < D a v := by unfold D; nlinarith
  have hv2 : 0 < v-r/2 := by
    have : a*P ≤ P := by nlinarith
    dsimp [r,P] at *
    nlinarith
  have hw : (v-r/2)*w=v-r*c z k v := mul_div_cancel₀ _ hv2.ne'
  constructor
  · rw [hw];ring
  · have eq : ((1-d)*P - (r*(c z k v)^2+(v-r/2)*w^2-v^2))*D a v = P * mem a k d z v := by
      have step : (v-r/2)*w^2*D a v*v = (v-r*c z k v)^2 := by
        rw [mul_assoc _ (D a v) v, show D a v * v=v-r/2 by unfold D;dsimp [r,P];ring]
        rw [← hw]
        ring
      apply mul_right_cancel₀ hv.ne'
      unfold mem num D at *
      dsimp [r,P] at *
      linear_combination -step
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hd
    rw [eq]
    exact mul_nonneg hp.le cert

def extra (a k z v : ℝ) :=
  let r := a*(v*(1-v))
  (v-r/2)*(1-(v-r*c z k v)/(v-r/2))^2

lemma extra_eq (a k z v : ℝ) (hv : 0<v) (hu : v<1) (_ha : 0<a) (hb : a≤1) :
    extra a k z v * D a v = a^2*(v*(1-v))*num z k v := by
  have h : 0 < v-a*(v*(1-v))/2 := by
    have e : 0 < v*(1-v) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hb e.le]
  let r := a*(v*(1-v))
  let w := (v-r*c z k v)/(v-r/2)
  have hw : (v-r/2)*w=v-r*c z k v := mul_div_cancel₀ _ h.ne'
  have aux : (v-r/2)*(1-w)=r*(c z k v-1/2) := by linarith
  change (v-r/2)*(1-w)^2 * D a v = _
  apply mul_right_cancel₀ hv.ne'
  rw [mul_assoc _ (D a v) v, show D a v * v=v-r/2 by unfold D;dsimp [r];ring]
  unfold num
  dsimp [r] at *
  have e := congrArg (fun x : ℝ => x^2) aux
  linear_combination e

lemma anchor_variance (a k z v d : ℝ) (hv : 0<v) (hu : v<1)
    (ha : 0<a) (hb : a≤1) (cert : 0 ≤ anc a k d z v) :
    a*(v*(1-v))*z^2 + extra a k z v + extra a k z (1-v) ≤ (1-d)*(v*(1-v)) := by
  have he := extra_eq a k z v hv hu ha hb
  have hf := extra_eq a k z (1-v) (by linarith) (by linarith) ha hb
  have hd : 0 < D a v := by unfold D; nlinarith
  have hd2 : 0 < D a (1-v) := by unfold D; nlinarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hd hd2)
  have h := mul_nonneg (show 0 ≤ v*(1-v) by nlinarith) cert
  unfold anc at h
  apply le_trans h
  apply le_of_eq
  linear_combination D a (1-v)*he + D a v*hf



def alpha (v y : ℝ) := A v y/B y
def eta (y : ℝ) := 3/E y
def delta (y : ℝ) := H y/(4*G y)

lemma pars (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) :
    0 < alpha v y ∧ alpha v y ≤ 11/16 ∧ alpha (1-v) y = alpha v y := by
  have hb : 0 < B y := by unfold B; positivity
  have he : 0 ≤ 1-2*y := by linarith
  have ha : 0 < A v y := by unfold A; positivity
  unfold alpha
  refine ⟨div_pos ha hb, (div_le_iff₀ hb).mpr ?_, ?_⟩
  · unfold A B
    have u : (2*v-1)^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left u he]
  · unfold A; ring

lemma symmetry (v y : ℝ) :
    c (1+y) (eta y) v + c (1+y) (eta y) (1-v) = 1+(1+y) := by
  unfold c; ring

lemma coeff (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) :
    1/2 ≤ c (1+y) (eta y) v ∧
    alpha v y*(1-v)*c (1+y) (eta y) v ≤ 1 := by
  obtain ⟨ha,hb,_⟩ := pars _ _ hv ht hy hu
  have he : 0 < eta y := by unfold eta E; positivity
  have hu' : eta y ≤ 3/10 := by
    unfold eta E
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hk : 0 ≤ 1/2+eta y*(2*v-1) := by nlinarith
  have hz : 0 ≤ 1+y := by linarith
  constructor
  · unfold c; linarith [mul_nonneg hz hk]
  · have t : 0 ≤ c (1+y) (eta y) v := by unfold c; positivity
    rcases le_total v (1/2) with h|h
    · have h1 : 1/2+eta y*(2*v-1) ≤ 1/2 := by nlinarith
      have h2 : c (1+y) (eta y) v ≤ 5/4 := by
        unfold c; nlinarith [mul_le_mul_of_nonneg_left h1 hz]
      have h3 : alpha v y*(1-v) ≤ 11/16 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h3 t]
    · have h1 : 1/2+eta y*(2*v-1) ≤ 4/5 := by nlinarith
      have h2 : c (1+y) (eta y) v ≤ 2 := by
        unfold c; nlinarith [mul_le_mul_of_nonneg_left h1 hz]
      have h3 : alpha v y*(1-v) ≤ 11/32 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h3 t]

set_option maxHeartbeats 6000000 in
theorem certify (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) :
    0 ≤ mem (alpha v y) (eta y) (delta y) (1+y) v ∧
    0 ≤ anc (alpha v y) (eta y) (delta y) (1+y) v := by
  have hb : 0 < B y := by unfold B; positivity
  have he : 0 < E y := by unfold E; positivity
  have hg : 0 < G y := by unfold G; positivity
  have ha : A (1-v) y = A v y := by unfold A; ring
  constructor
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 8*G y*(E y)^2*(B y)^2 by positivity)
    apply le_trans (M_pos _ _ hv ht hy hu)
    apply le_of_eq
    unfold M Dn J C mem num D c alpha eta delta
    field_simp
    ring
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 16*G y*(E y)^2*(B y)^3 by positivity)
    apply le_trans (N_pos _ _ hv ht hy hu)
    apply le_of_eq
    unfold N Dn J C anc num D c alpha eta delta
    rw [ha]
    field_simp
    ring

lemma posterior (t L U : ℝ) (ht : 0 ≤ t) (htu : t ≤ L) (hl : 0 < L)
    (hl' : L ≤ 5/3) (hu : 0 ≤ U) (hu' : U ≤ 1+t/2+2*t^2/3) :
    (L-t)*U^2 ≤ L*(1+3*t/4)^2 := by
  have h : (1-3*t/10)*(1+t/2+2*t^2/3) ≤ 1+3*t/4 := by
    have a : 0 ≤ 11/20-31*t/60+t^2/5 := by nlinarith [sq_nonneg (t-31/24)]
    nlinarith [mul_nonneg ht a]
  have h' : 0 ≤ 1-3*t/10 := by linarith
  have g := (mul_le_mul_of_nonneg_left hu' h').trans h
  have h2 : L-t ≤ L*(1-3*t/10)^2 := by
    nlinarith [mul_nonneg hl.le (sq_nonneg t)]
  have g2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h' hu) g 2) hl.le
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg U)]

lemma ratio (y : ℝ) :
    2*(1-delta y)=3/2+4/3*(((1+y)^2-1)/((1+y)^2+2))*(1-((1+y)^2-1)/((1+y)^2+2)) := by
  have h : 0 < (1+y)^2+2 := by positivity
  unfold delta H G
  field_simp
  ring

lemma comparison (F T Q R a r : ℝ)
    (ht : Q ≤ T) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 4*Q ≤ 9*a)
    (hf : F ≤ 4/3*(T-Q)+(3/2+4/3*r*(1-r))*Q)
    (hR : T+2*r*(1-r)*a ≤ R) : F ≤ 3/2*R := by
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ r*(1-r) by nlinarith)]

#print axioms pars
#print axioms coeff
#print axioms symmetry
#print axioms certify
#print axioms posterior
#print axioms ratio
#print axioms comparison



#print axioms member_variance
#print axioms anchor_variance
end
end Terminal
