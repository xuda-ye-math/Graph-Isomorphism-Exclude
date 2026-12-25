module

public import GIReduce.Bound.LogSquared.Wide.Diagonal

@[expose] public section

/-!
# Reusing a faithful square at the original class parameter
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

variable (p : GeneratorCoset (G × G)) (R : Numbered D s (G × G))
    (hc : GammaHat d (joint p (sync p)))

def square : Numbered d s (joint p (sync p)) :=
  { numbered p (sync p) R with classBound := hc }

def child : Faithful.Input d :=
  (square p R hc).request (left p (sync p)) (right p (sync p))

theorem child_size : (child p R hc).measure ≤ (s+2)^5 :=
  (square p R hc).request_length _ _

variable (u : List G) (hu : listGroup u = ⊤)
    (a : Option (GeneratorCoset (square p R hc).action.range))

def promote : Option (GeneratorCoset R.action.range) :=
  (extend (joint p (sync p)) ((square p R hc).recover a)).map
    (GeneratorCoset.project R.action.rangeRestrict)

include hu in
theorem promote_good (ha : (child p R hc).Good a) :
    (R.request p (Paired.diagonalCoset u)).Good (promote p R hc a) := by
  constructor
  · have h := recover p (sync p) _ ((square p R hc).recover_exact _ _ a ha)
    rw [sync_exact,← Paired.diagonalCoset_exact hu] at h
    change (GeneratorCoset.interpret (promote p R hc a)).solutions = _
    rw [promote,projected_solutions,h,R.request_target]
    rfl
  change ∀ v : GeneratorCoset R.action.range, promote p R hc a = some v →
    v.generators.length ≤ s^2
  intro v hv
  cases a with
  | none => contradiction
  | some b =>
    cases Option.some.inj hv
    simp only [GeneratorCoset.project,List.length_map]
    exact ha.2 b rfl

end GI.LogSquared.Wide
