module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameFamily

@[expose] public section

/-! # Reuse a single reader for the source and target frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open TensorEntry

def Coherent {F A : Type} [Field F] {z : A → Grid F}
    {p : ∀ a, (z a).X → Prop} (f : Family z p) : Prop :=
  ∀ a x (h : p a x), ∃ k : p a ((z a).origin x),
    (f.atSlot a x h).source = (f.atSlot a ((z a).origin x) k).target

open GI.Vector.Coordinates GI.Position.Batches.Mixed
variable {F G X ι I : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (D : Slots F Y W)
    (B : ∀ i, Σ n : ℕ, Basis (Fin n) F (W i))
    (C : ∀ y : Subtype D.small, Σ m : ℕ, Basis (Fin m) F (Y.Small D.U (D.rows y)))

theorem samePort (g : Y.ambient) (x : Subtype D.small) :
    ∃ k : D.small (D.extension.π g x.val),
      (passageAt D B C g x).source =
        (passageAt D B C g ⟨D.extension.π g x.val,k⟩).target :=
  ⟨source_small D g x,rfl⟩

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
