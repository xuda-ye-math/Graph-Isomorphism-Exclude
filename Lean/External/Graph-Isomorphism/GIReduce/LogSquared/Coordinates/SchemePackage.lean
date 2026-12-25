module

public import GIReduce.LogSquared.Coordinates.SchemeModel
public import GIReduce.LogSquared.Coordinates.NativeBranch
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Fixed

@[expose] public section

/-!
# From a scanned tensor model to the restricted comparison interface
-/

namespace GI.LogSquared.Coordinates

noncomputable section
open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Vector.Coordinates

namespace SlotModel
variable {G X ι H F V : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} [Group H] [AddCommGroup V] [Module F V] {ρ : LinearRight F H V}
    {D : Decomposition ρ} (A : D.Scheme) (a : Pieces.Label A.pieces)
    (K : Subgroup (A.labels.stabilizer a)) (S : Slots F Y (A.Slot a))

def package (lines : D.X → Prop) [test : DecidablePred lines]
    (e : ∀ x, lines x → A.Slot a x ≃ₗ[F] F) (hl : ∀ x, lines x → ¬S.small x)
    (f : K →* Y.ambient)
    (h : ∀ g : K, S.Matches lines (f g) ((A.fixed a).π g.val) ((A.fixed a).lift g.val))
    {k : ℕ} (b : Module.Basis (Fin k) F (A.family.W a)) :
    Native.Realization Y f ((A.family.fixed a).comap K.subtype) where
  model := action S
  factor g := scheme A a K S lines e hl g _ (h g)
  size := k
  basis := b

end SlotModel
end
end GI.LogSquared.Coordinates

