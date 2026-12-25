module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMotionIndex

@[expose] public section

/-! # Trace each moving slot and its board row in a single step -/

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

theorem motion_exists (g : Y.ambient) (x : Subtype D.small) :
    ∃ z : Subtype D.small,
      g.val.outer (D.rows x).val = (D.rows z).val ∧ D.extension.π g x.val = z.val := by
  refine ⟨D.rows.symm (Y.smallPermutation g (D.rows x)),?_,through D g x⟩
  rw [D.rows.apply_symm_apply]
  rfl

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
