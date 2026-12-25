module

public import GIReduce.LogSquared.Positions.PrefixScalar

@[expose] public section

/-!
# Using the alignment representative and subgroup list from one span answer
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


abbrev SpanAnswer := R.SpanReply (batch D B.val) (spaceAt D R x B) (targetSpace D R y z J)
  (η q.rep*z)

variable (c : GeneratorCoset (batch D B.val)) (he : c.solutions = spanRequest D η R x y z B J q)

def pivotOf : Pivot D η R x y z B J q where
  m := c.rep
  d := 1
  carries := by
    obtain ⟨d,hd⟩ := R.rep_aligns (batch D B.val) (spaceAt D R x B)
      (targetSpace D R y z J) (η q.rep*z) c he
    rw [mul_assoc]
    exact (scalar_map D R _ _ d).symm.trans hd

omit [Fintype ι] in
include he in
theorem span_list :
    listGroup (c.generators.map (batch D B.val).subtype) = eligible D R x B :=
  R.span_generates (batch D B.val) (spaceAt D R x B)
    (targetSpace D R y z J) (η q.rep*z) c he

def spanList : List (eligible D R x B) :=
  asMembers _ _ (span_list D η R x y z B J q c he)

omit [Fintype ι] in
theorem span_top : listGroup (spanList D η R x y z B J q c he) = ⊤ :=
  asMembers_generated _ _ _

omit [Fintype ι] in
theorem span_length : (spanList D η R x y z B J q c he).length = c.generators.length := by
  simp only [spanList,asMembers,List.length_map,List.length_attach]

end Chart

end Mixed
end GI.LogSquared.Positions
end

