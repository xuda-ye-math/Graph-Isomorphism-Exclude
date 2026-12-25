module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionDescend

@[expose] public section

/-! # Intertwine the ambient fourth-power product with any prescribed slot operators -/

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
    (r : Physical.Row C c main)
open Module GI.Vector.Coordinates GI.Vector.Affine.Frame Native.Physical
open FourthPower Decompose Decompose.Effective


variable (A : ∀ i, ActiveEnd C i)
    (U : ∀ x, End N.powerBase.K (slotsAt C c main (label C c main r) x))

def Compatible (x : C.activeSlots ⊕ C.otherSlots) : Prop :=
  ∀ v, (mixedPieces C c main x).q (label C c main r x) (factors C c main r A x v) =
    U x ((mixedPieces C c main x).q (label C c main r x) v)

set_option maxHeartbeats 550000 in
theorem product_descends (h : ∀ x, Compatible C c main r A U x) (v : N.Fourth) :
    (joinedColumns C c main (label C c main r)).q (projector C c main r A v) =
      PiTensorProduct.map U ((joinedColumns C c main (label C c main r)).q v) := by
  let e := Diagonal.order (C.refined N.powerBase.K)
  have w := TensorEntry.descendProduct (mixedPieces C c main) (label C c main r)
    (factors C c main r A) U h (e (N.fourthExtension v))
  exact (congrArg (Pieces.project (mixedPieces C c main) (label C c main r))
    (projector_action C c main r A v)).trans w

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
