import Init

/- Integer units. Every third-query decision has denominator M.
   Each first pair has probability 1/4. Outputs have denominator D. -/
namespace Four
structure Rule where
  D : Nat
  agree : Nat
  disagree : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def M : Nat := 1000000
def fixed : Rule := ⟨2500518000000, 166494, 166494,
    871428022482, 814544988759, 674586977518, 912965511241⟩
def feedback : Rule := ⟨3677800690875000, 163320, 138180,
    1148209375691175, 1159333094302159, 1016911461433825, 1350136918290841⟩

-- Two of the same weight and one of the other weight.
def out (D a b : Nat) (x y z : Bool) : Nat :=
  if x == y then
    if x == z then (if x then D else 0)
    else (if z then a else D-a)
  else (if z then D-b else b)

def path (r : Rule) (f : Nat → Nat) (l h l' h' : Bool) : Nat :=
  let p := if l == h then r.agree else r.disagree
  p * f (out r.D r.a r.b l l' h) + (M-p) * f (out r.D r.c r.d h h' l)

def moment (r : Rule) (f : Nat → Nat) (l m h k : Bool) : Nat :=
  path r f l h m k + path r f l k m h + path r f m h l k + path r f m k l h

def valid (r : Rule) (bound : Nat) (l m h k : Bool) : Bool :=
  let t := l.toNat + m.toNat + 2*(h.toNat+k.toNat)
  let u := moment r id l m h k
  let v := moment r (fun x => x*x) l m h k
  moment r (fun _ => 1) l m h k == 4*M &&
    6*u == 4*M*t*r.D &&
    decide (36*100000000*v < 4*M*r.D*r.D*(36*bound + 100000000*t*t))

theorem range (l m h : Bool) :
    out fixed.D fixed.a fixed.b l m h ≤ fixed.D ∧
    out fixed.D fixed.c fixed.d l m h ≤ fixed.D ∧
    out feedback.D feedback.a feedback.b l m h ≤ feedback.D ∧
    out feedback.D feedback.c feedback.d l m h ≤ feedback.D ∧
    0 < feedback.disagree ∧ feedback.disagree < feedback.agree ∧ feedback.agree < M ∧
    0 < fixed.agree ∧ fixed.agree = fixed.disagree ∧ fixed.agree < M := by
  cases l <;> cases m <;> cases h <;> decide

set_option maxHeartbeats 5000000 in
theorem check (l m h k : Bool) :
    valid fixed 2022102 l m h k = true ∧ valid feedback 2014574 l m h k = true := by
  cases l <;> cases m <;> cases h <;> cases k <;> decide

#print axioms range
#print axioms check
end Four
