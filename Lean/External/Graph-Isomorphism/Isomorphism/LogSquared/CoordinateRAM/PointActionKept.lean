module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellWidths

@[expose] public section

/-! # Recover the original projection in a surviving cell -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
open Module GI.Vector.Coordinates


theorem surviving_projection (i : C.activeSlots) (he : (Native.refined C c main).rows i = none)
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace i)) :
    Native.identify C i c main a he ((Physical.mixedPieces C c main (.inl i)).q (a (.inl i)) v) =
      (Native.original C c main a).projectAt i v := by
  let _ := C.fieldEquality
  exact (changes C c main).keep_apply (initial C) (SlotData.positive (Native.positive C)) a (.inl i) he v

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
