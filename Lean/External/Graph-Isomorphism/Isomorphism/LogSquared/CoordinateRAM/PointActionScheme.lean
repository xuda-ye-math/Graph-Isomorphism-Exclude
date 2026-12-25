module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSlots

@[expose] public section

/-! # Keep the label space and its slotwise operator in a common scheme -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.FiniteAlgebra GI.Position.Batches.Mixed GI.Vector.Coordinates

namespace SchemeEntry
variable {G X ι H F V : Type} [Field F] [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} [Group H] [AddCommGroup V] [Module F V] {ρ : LinearRight F H V}
    {D : Decomposition ρ} (A : D.Scheme) (a : Pieces.Label A.pieces)
    (S : Slots F Y (A.Slot a))


def build : GI.LogSquared.Coordinates.LineModel Y F (A.family.W a) :=
  GI.LogSquared.Coordinates.SlotModel.action S

def run (g : Y.ambient) (v : A.family.W a) : A.family.W a :=
  S.extension.operator g v

theorem eval_eq (g : Y.ambient) (v : A.family.W a) :
    (GI.LogSquared.Coordinates.SlotModel.action S).model.act g v = run A a S g v := rfl

end SchemeEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
