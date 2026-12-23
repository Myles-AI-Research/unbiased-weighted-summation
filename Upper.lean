import Mathlib.Data.Real.Basic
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

def M0 (y : ℝ) := (3708)*y^0 + (402216)*y^1 + (1595480)*y^2 + (4831168)*y^3 + (4774460)*y^4 + (-8818728)*y^5 + (-25764064)*y^6 + (-21242336)*y^7 + (-7867008)*y^8 + (-1242624)*y^9 + (49920)*y^10 + (25600)*y^11
lemma M0_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M0 y := by
  have h : M0 y = (3708)*y^0 + (402216)*y^1 + (1595480)*y^2 + (5210336617/1944)*y^3 + (49920)*y^10 + (25600)*y^11 + (5-12*y)*((836290795/1944)*y^3 + (321950663/162)*y^4 + (81159134/27)*y^5 + (18551992/9)*y^6 + (2096192/3)*y^7 + (103552)*y^8) := by
    unfold M0
    ring
  rw [h]
  positivity

def M1 (y : ℝ) := (79992)*y^0 + (1886064)*y^1 + (10780400)*y^2 + (34808512)*y^3 + (34596600)*y^4 + (-66709552)*y^5 + (-186507776)*y^6 + (-155018944)*y^7 + (-60696832)*y^8 + (-11614976)*y^9 + (-519680)*y^10 + (76800)*y^11
lemma M1_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M1 y := by
  have h : M1 y = (79992)*y^0 + (1886064)*y^1 + (10780400)*y^2 + (1305486348883/69984)*y^3 + (76800)*y^11 + (5-12*y)*((226110510985/69984)*y^3 + (85575576437/5832)*y^4 + (10630946833/486)*y^5 + (1230952762/81)*y^6 + (147659912/27)*y^7 + (8873632/9)*y^8 + (129920/3)*y^9) := by
    unfold M1
    ring
  rw [h]
  positivity

def M2 (y : ℝ) := (220644)*y^0 + (3824680)*y^1 + (30686328)*y^2 + (109269664)*y^3 + (109499844)*y^4 + (-214971208)*y^5 + (-583871952)*y^6 + (-488126752)*y^7 + (-198324288)*y^8 + (-42093568)*y^9 + (-3490560)*y^10 + (25600)*y^11
lemma M2_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M2 y := by
  have h : M2 y = (220644)*y^0 + (3824680)*y^1 + (30686328)*y^2 + (2701662077519/46656)*y^3 + (25600)*y^11 + (5-12*y)*((479284673213/46656)*y^3 + (181004013337/3888)*y^4 + (22270668389/324)*y^5 + (1301225137/27)*y^6 + (162351956/9)*y^7 + (10886992/3)*y^8 + (290880)*y^9) := by
    unfold M2
    ring
  rw [h]
  positivity

def M3 (y : ℝ) := (237456)*y^0 + (4767600)*y^1 + (51233152)*y^2 + (190807776)*y^3 + (187553936)*y^4 + (-383586512)*y^5 + (-1010097248)*y^6 + (-842603968)*y^7 + (-347425152)*y^8 + (-76870912)*y^9 + (-7490560)*y^10 + (-128000)*y^11
lemma M3_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M3 y := by
  have h : M3 y = (237456)*y^0 + (4767600)*y^1 + (51233152)*y^2 + (41618080635139/419904)*y^3 + (5-12*y)*((7700573547673/419904)*y^3 + (2852692175237/34992)*y^4 + (346830781249/2916)*y^5 + (20275429997/243)*y^6 + (2570159716/81)*y^7 + (180031952/27)*y^8 + (5657920/9)*y^9 + (32000/3)*y^10) := by
    unfold M3
    ring
  rw [h]
  positivity

def M4 (y : ℝ) := (125316)*y^0 + (5244920)*y^1 + (56518792)*y^2 + (199410176)*y^3 + (183050116)*y^4 + (-413610552)*y^5 + (-1040540608)*y^6 + (-856918048)*y^7 + (-351168512)*y^8 + (-77343232)*y^9 + (-7504640)*y^10 + (-128000)*y^11
lemma M4_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M4 y := by
  have h : M4 y = (125316)*y^0 + (5244920)*y^1 + (56518792)*y^2 + (20563425614207/209952)*y^3 + (5-12*y)*((4260627931469/209952)*y^3 + (1492654552201/17496)*y^4 + (177922073477/1458)*y^5 + (20598555842/243)*y^6 + (2596772296/81)*y^7 + (181107872/27)*y^8 + (5668480/9)*y^9 + (32000/3)*y^10) := by
    unfold M4
    ring
  rw [h]
  positivity

def M5 (y : ℝ) := (94968)*y^0 + (5255824)*y^1 + (42017392)*y^2 + (125538688)*y^3 + (97460216)*y^4 + (-276265744)*y^5 + (-643455744)*y^6 + (-515666752)*y^7 + (-205590784)*y^8 + (-43057408)*y^9 + (-3530240)*y^10 + (25600)*y^11
lemma M5_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M5 y := by
  have h : M5 y = (94968)*y^0 + (5255824)*y^1 + (42017392)*y^2 + (3728779600327/69984)*y^3 + (25600)*y^11 + (5-12*y)*((1011383988133/69984)*y^3 + (315954393569/5832)*y^4 + (36337848397/486)*y^5 + (4111156306/81)*y^6 + (504324584/27)*y^7 + (33396256/9)*y^8 + (882560/3)*y^9) := by
    unfold M5
    ring
  rw [h]
  positivity

def M6 (y : ℝ) := (100764)*y^0 + (3475896)*y^1 + (19291432)*y^2 + (43857824)*y^3 + (22442236)*y^4 + (-108681560)*y^5 + (-223535632)*y^6 + (-170811104)*y^7 + (-64520000)*y^8 + (-12030976)*y^9 + (-523520)*y^10 + (76800)*y^11
lemma M6_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M6 y := by
  have h : M6 y = (100764)*y^0 + (3475896)*y^1 + (19291432)*y^2 + (1700268008027/139968)*y^3 + (76800)*y^11 + (5-12*y)*((887684780321/139968)*y^3 + (229890204205/11664)*y^4 + (24850345577/972)*y^5 + (1348791877/81)*y^6 + (156653540/27)*y^7 + (9186832/9)*y^8 + (130880/3)*y^9) := by
    unfold M6
    ring
  rw [h]
  positivity

def M7 (y : ℝ) := (58752)*y^0 + (1024400)*y^1 + (3966624)*y^2 + (6176992)*y^3 + (264192)*y^4 + (-19349744)*y^5 + (-33529376)*y^6 + (-23762496)*y^7 + (-8157824)*y^8 + (-1167104)*y^9 + (71680)*y^10 + (25600)*y^11
lemma M7_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M7 y := by
  have h : M7 y = (58752)*y^0 + (1024400)*y^1 + (536393100947/139968)*y^2 + (71680)*y^10 + (25600)*y^11 + (5-12*y)*((3761465417/139968)*y^2 + (15161980021/11664)*y^3 + (3083754929/972)*y^4 + (303285133/81)*y^5 + (61569476/27)*y^6 + (6483088/9)*y^7 + (291776/3)*y^8) := by
    unfold M7
    ring
  rw [h]
  positivity

set_option maxHeartbeats 30000000 in
theorem M_pos (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ M v y := by
  have e : M v y =
        v^0*(1-v)^7*M0 y +
        v^1*(1-v)^6*M1 y +
        v^2*(1-v)^5*M2 y +
        v^3*(1-v)^4*M3 y +
        v^4*(1-v)^3*M4 y +
        v^5*(1-v)^2*M5 y +
        v^6*(1-v)^1*M6 y +
        v^7*(1-v)^0*M7 y := by
    unfold M M0 M1 M2 M3 M4 M5 M6 M7 Dn J C H G E B A
    ring
  rw [e]
  have hM0 := M0_pos y hy hu
  have hM1 := M1_pos y hy hu
  have hM2 := M2_pos y hy hu
  have hM3 := M3_pos y hy hu
  have hM4 := M4_pos y hy hu
  have hM5 := M5_pos y hy hu
  have hM6 := M6_pos y hy hu
  have hM7 := M7_pos y hy hu
  positivity
#print axioms M_pos

def N0 (y : ℝ) := (1304064)*y^0 + (12793152)*y^1 + (51586528)*y^2 + (278252288)*y^3 + (800345536)*y^4 + (973658304)*y^5 + (266878944)*y^6 + (-421175808)*y^7 + (-310182144)*y^8 + (38673408)*y^9 + (116814336)*y^10 + (55377920)*y^11 + (11161600)*y^12 + (819200)*y^13
lemma N0_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N0 y := by
  have h : N0 y = (1304064)*y^0 + (12793152)*y^1 + (51586528)*y^2 + (278252288)*y^3 + (800345536)*y^4 + (973658304)*y^5 + (112613872/3)*y^6 + (38673408)*y^9 + (116814336)*y^10 + (55377920)*y^11 + (11161600)*y^12 + (819200)*y^13 + (5-12*y)*((137604592/3)*y^6 + (25848512)*y^7) := by
    unfold N0
    ring
  rw [h]
  positivity

def N1 (y : ℝ) := (7523568)*y^0 + (103117320)*y^1 + (719133888)*y^2 + (3338776528)*y^3 + (7114926864)*y^4 + (4270361352)*y^5 + (-7716803968)*y^6 + (-15835542528)*y^7 + (-11889920256)*y^8 + (-4263995008)*y^9 + (-534070272)*y^10 + (144015360)*y^11 + (55091200)*y^12 + (4915200)*y^13
lemma N1_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N1 y := by
  have h : N1 y = (7523568)*y^0 + (103117320)*y^1 + (719133888)*y^2 + (3338776528)*y^3 + (3884302237387/648)*y^4 + (144015360)*y^11 + (55091200)*y^12 + (4915200)*y^13 + (5-12*y)*((145234074097/648)*y^4 + (75166717421/54)*y^5 + (16176439826/9)*y^6 + (3439826344/3)*y^7 + (373877024)*y^8 + (44505856)*y^9) := by
    unfold N1
    ring
  rw [h]
  positivity

def N2 (y : ℝ) := (20689920)*y^0 + (474798272)*y^1 + (4100663904)*y^2 + (16769981184)*y^3 + (28092293824)*y^4 + (-952697792)*y^5 + (-71701436832)*y^6 + (-111946997504)*y^7 + (-83966710016)*y^8 + (-35233988608)*y^9 + (-8268830208)*y^10 + (-766607360)*y^11 + (51712000)*y^12 + (10649600)*y^13
lemma N2_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N2 y := by
  have h : N2 y = (20689920)*y^0 + (474798272)*y^1 + (4100663904)*y^2 + (16769981184)*y^3 + (72274132047199/17496)*y^4 + (51712000)*y^12 + (10649600)*y^13 + (5-12*y)*((83845728139501/17496)*y^4 + (16491338951753/1458)*y^5 + (3111845750666/243)*y^6 + (675935240968/81)*y^7 + (87327958688/27)*y^8 + (6441187456/9)*y^9 + (191651840/3)*y^10) := by
    unfold N2
    ring
  rw [h]
  positivity

def N3 (y : ℝ) := (44677440)*y^0 + (1417977568)*y^1 + (12787424256)*y^2 + (47802213056)*y^3 + (66331042496)*y^4 + (-42492656928)*y^5 + (-262729470208)*y^6 + (-376293323776)*y^7 + (-281703553024)*y^8 + (-124271007232)*y^9 + (-33110618112)*y^10 + (-4713021440)*y^11 + (-233472000)*y^12 + (6553600)*y^13
lemma N3_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N3 y := by
  have h : N3 y = (44677440)*y^0 + (1417977568)*y^1 + (12787424256)*y^2 + (219473184157931/6561)*y^3 + (6553600)*y^13 + (5-12*y)*((18831427140497/6561)*y^3 + (44078339700148/2187)*y^4 + (29067242380016/729)*y^5 + (10485141651904/243)*y^6 + (2292161476352/81)*y^7 + (312529994752/27)*y^8 + (26336182784/9)*y^9 + (1202575360/3)*y^10 + (19456000)*y^11) := by
    unfold N3
    ring
  rw [h]
  positivity

def N4 (y : ℝ) := (77455872)*y^0 + (2731317760)*y^1 + (24472605632)*y^2 + (86745129472)*y^3 + (106307810176)*y^4 + (-117431745792)*y^5 + (-535756937792)*y^6 + (-740491962112)*y^7 + (-553597771264)*y^8 + (-249168591872)*y^9 + (-69488483328)*y^10 + (-11032821760)*y^11 + (-796876800)*y^12 + (-11468800)*y^13
lemma N4_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N4 y := by
  have h : N4 y = (77455872)*y^0 + (2731317760)*y^1 + (24472605632)*y^2 + (77774360051868691/1889568)*y^3 + (5-12*y)*((17227292150855881/1889568)*y^3 + (6793389034481909/157464)*y^4 + (1050489933239857/13122)*y^5 + (185855888705722/2187)*y^6 + (40720982888648/729)*y^7 + (5671934627488/243)*y^8 + (501016513664/81)*y^9 + (25575400960/27)*y^10 + (601241600/9)*y^11 + (2867200/3)*y^12) := by
    unfold N4
    ring
  rw [h]
  positivity

def N5 (y : ℝ) := (94829472)*y^0 + (3394743856)*y^1 + (30235526784)*y^2 + (105307179744)*y^3 + (123511872608)*y^4 + (-158377716688)*y^5 + (-673493945088)*y^6 + (-921465708544)*y^7 + (-688563707392)*y^8 + (-311658104576)*y^9 + (-87991621632)*y^10 + (-14350090240)*y^11 + (-1111244800)*y^12 + (-22937600)*y^13
lemma N5_pos (y : ℝ) (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N5 y := by
  have h : N5 y = (94829472)*y^0 + (3394743856)*y^1 + (30235526784)*y^2 + (19981152460567313/472392)*y^3 + (5-12*y)*((5953023358612067/472392)*y^3 + (2163038347139719/39366)*y^4 + (657392099017894/6561)*y^5 + (231327427632824/2187)*y^6 + (50712241800544/729)*y^7 + (7105597261184/243)*y^8 + (635616514816/81)*y^9 + (33338455040/27)*y^10 + (840601600/9)*y^11 + (5734400/3)*y^12) := by
    unfold N5
    ring
  rw [h]
  positivity

set_option maxHeartbeats 30000000 in
theorem N_pos (v y : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ 1-v)
    (hy : 0 ≤ y) (hu : 0 ≤ 5-12*y) : 0 ≤ N v y := by
  have e : N v y =
        v^0*(1-v)^10*N0 y +
        v^1*(1-v)^9*N1 y +
        v^2*(1-v)^8*N2 y +
        v^3*(1-v)^7*N3 y +
        v^4*(1-v)^6*N4 y +
        v^5*(1-v)^5*N5 y +
        v^6*(1-v)^4*N4 y +
        v^7*(1-v)^3*N3 y +
        v^8*(1-v)^2*N2 y +
        v^9*(1-v)^1*N1 y +
        v^10*(1-v)^0*N0 y := by
    unfold N N0 N1 N2 N3 N4 N5 Dn J C H G E B A
    ring
  rw [e]
  have hN0 := N0_pos y hy hu
  have hN1 := N1_pos y hy hu
  have hN2 := N2_pos y hy hu
  have hN3 := N3_pos y hy hu
  have hN4 := N4_pos y hy hu
  have hN5 := N5_pos y hy hu
  positivity
#print axioms N_pos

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
