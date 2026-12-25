module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStationary

@[expose] public section

/-! # Identify the source row by the outer permutation on the small positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Vector.Coordinates GI.Position.Batches.Mixed
namespace TensorEntry
variable {G X ι I : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {F : Type} [Field F] {Y : Layout G X ι} {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] (D : Slots F Y W)

theorem through (g : Y.ambient) (x : Subtype D.small) :
    D.extension.π g x.val =
      (D.rows.symm (Y.smallPermutation g (D.rows x))).val :=
  Equiv.Perm.ofSubtype_apply_of_mem (D.moving.π g) x.property

theorem small_source (g : Y.ambient) (x z : Subtype D.small)
    (hz : g.val.outer (D.rows x).val = (D.rows z).val) :
    D.extension.π g x.val = z.val := by
  have he : Y.smallPermutation g (D.rows x) = D.rows z := Subtype.ext hz
  rw [through,he,D.rows.symm_apply_apply]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
