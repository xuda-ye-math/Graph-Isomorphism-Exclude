module

public import GIReduce.LogSquared.Positions.TreeCutPlan

@[expose] public section

/-!
# Complete the two aligned subspaces by a slice and an affine fibre
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)

variable [Finite G] [FiniteDimensional F V] {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    (e : ℕ)

def differenceCost (e : ℕ) (X B : Submodule F V) :=
  e * finrank F (Differences (show X ⊓ B ≤ B from inf_le_right))

variable (hs : X ⊔ B = ⊤) (ht : Y ⊔ B = ⊤)

def intersection
    (second : Plan R fee (labels (U.inside hb) (slice X B) (slice Y B)) (charge e (slice X B)))
    (third : ∀ (c : GeneratorCoset G) (he : c.solutions = labels U (X ⊓ B) (Y ⊓ B)),
      Plan R fee (fibre (residual U hb hs ht c he)) (differenceCost e X B)) :
    Plan R fee (labels U X Y) (charge e (slice X B) + differenceCost e X B) := by
  have needed : labels U X Y ⊆ labels U (X ⊓ B) (Y ⊓ B) := by
    intro g hg
    change U.move (X ⊓ B) g = Y ⊓ B
    rw [U.move_inf,show U.move X g = Y from hg,hb g]
  refine sequence needed (rename second (slice_labels U hb)) ?_
  intro c he
  exact finish (rename (third c he) (residual_eq U hb hs ht c he))
    (Tail.restore c U.spaces X Y (U.required hb c he))

omit [Finite G] [FiniteDimensional F V] in
theorem inside_cost (X B : Submodule F V) :
    charge e (slice (X.submoduleOf (X ⊔ B)) (B.submoduleOf (X ⊔ B))) = charge e (slice X B) := by
  unfold charge
  rw [slice_rank,inside_meet,inner_dim F (inf_le_left.trans le_sup_left),
    inner_dim F le_sup_right,slice_rank]

omit [Finite G] in
theorem residual_cost (X B : Submodule F V) :
    differenceCost e (X.submoduleOf (X ⊔ B)) (B.submoduleOf (X ⊔ B)) =
      e * (finrank F (X.map B.mkQ) * (finrank F B - finrank F (X ⊓ B : Submodule F V))) := by
  unfold differenceCost
  rw [section_rank,sum_dimension,inner_dim F le_sup_right,inside_meet,
    inner_dim F (inf_le_left.trans le_sup_left)]

end Cut

end Mixed
end GI.LogSquared.Positions
end

