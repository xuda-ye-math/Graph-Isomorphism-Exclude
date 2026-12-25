module

public import GIReduce.LogSquared.Positions.ChartPrefix

@[expose] public section

/-!
# The actual scalar product coset from the saved complement replies
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable (reply : ((globalHeavy D).Frame × Option (Heavy A w u)) →
    eligible D R x B → Option (GeneratorCoset (remainder D η B)))


abbrev productPair := eligible D R x B × remainder D η B

variable (service : ∀ p : Pair (productPair D η R x B), p.Reply)

abbrev frameEq : DecidableEq (globalHeavy D).Frame := by
  let _ : ∀ i, DecidableEq ((globalHeavy D).V i) :=
    vectorEq D (Main D).subtype (main_names D)
  let _ : ∀ i, DecidableEq ((globalHeavy D).covectors i) :=
    formEq D (Main D).subtype (main_names D)
  unfold Named.Frame Named.Vectors Named.Forms
  infer_instance

def matching : Plan (productPair D η R x B) (Result (productPair D η R x B)) :=
  let _ : DecidableEq (atBatch D R x B).Frame := frameEq D
  Prefix.solve (atBatch D R x B) (data D η R x B l hl reply) (4*r)

include h in
theorem matching_valid
    (hr : ∀ i ∈ queries D R x B l hl, answers (reply i.1 i.2) =
      compareAt D η R x y E z B J q a hc i.1 i.2) :
    Valid D η R x y E z B J q
      (some (a,(matching D η R x B l hl reply).run service)) := by
  let _ : DecidableEq (atBatch D R x B).Frame := frameEq D
  have ht := Prefix.solve_exact _ _ _ _ _
    (data_correct D η R x y E z B J q a hc l hl h reply hr)
    service (check_law D η R x y E z B J q a hc)
  intro g v
  unfold matching
  rw [ht]
  constructor
  · rintro hg ⟨m,i⟩ hm
    exact hg m ((marks_iff D r m i).mp hm) i
  · intro hg m hm i
    exact hg (m,i) ((marks_iff D r m i).mpr hm)

end Chart

end Mixed
end GI.LogSquared.Positions
end

