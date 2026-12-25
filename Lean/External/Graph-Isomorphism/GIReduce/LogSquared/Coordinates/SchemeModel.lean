module

public import GIReduce.LogSquared.Coordinates.SlotModel
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Fixed

@[expose] public section

/-!
# Compare a mixed slot model with the genuine linear action on a quotient
-/

namespace GI.LogSquared.Coordinates

noncomputable section
open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Vector.Coordinates

namespace SlotModel
variable {G X ι H F V : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} [Group H] [AddCommGroup V] [Module F V] {ρ : LinearRight F H V}
    {D : Decomposition ρ} (A : D.Scheme) (a : Pieces.Label A.pieces)
    (K : Subgroup (A.labels.stabilizer a)) (S : Slots F Y (A.Slot a))

theorem scheme (lines : D.X → Prop) [DecidablePred lines]
    (e : ∀ x, lines x → A.Slot a x ≃ₗ[F] F) (hl : ∀ x, lines x → ¬S.small x)
    (g : K) (t : Y.ambient)
    (h : S.Matches lines t ((A.fixed a).π g.val) ((A.fixed a).lift g.val)) :
    ∃ c : Fˣ, ∀ v, (action S).model.act t v = (c : F) • (A.family.fixed a).act g.val v :=
  factor S (A.fixed a) lines e hl g.val t h _ (A.fixed_act a g.val)

end SlotModel
end

end GI.LogSquared.Coordinates

