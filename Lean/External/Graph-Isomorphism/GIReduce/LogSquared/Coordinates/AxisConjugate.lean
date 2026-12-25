module

public import GIReduce.LogSquared.Coordinates.AxisTransport

@[expose] public section

/-! # Use the orbit transport on the represented prime-field matrix unit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)


variable (i : C.activeSlots)

open TensorIndex

abbrev baseUnit (r s : Fin (SlotFrame.size C i)) :=
  axisUnit (SlotFrame.display C i) r s

theorem transportedUnit (r s : Fin (SlotFrame.size C (first C i))) :
    (firstUnit C i r s).restrictScalars (ZMod p) =
      N.action.onEnd.act ((orbits C).transport i)
        (SlotFrame.rep C (first C i) (baseUnit C (first C i) r s)) := by
  have he := Along.transported (π := C.activePerm) C.refinement.system
    ((orbits C).transport i) i (first C i) ((orbits C).kind_target i)
    (baseUnit C (first C i) r s)
  exact LinearMap.ext fun v => LinearMap.congr_fun he v

end Physical

end GI.LogSquared.Coordinates.Native
end
