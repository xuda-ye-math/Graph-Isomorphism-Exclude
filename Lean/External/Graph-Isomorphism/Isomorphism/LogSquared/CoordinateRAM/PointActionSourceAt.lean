module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBoardSlot
public import Isomorphism.LogSquared.CoordinateRAM.PointActionRowSource

@[expose] public section

/-! # Identify the actual slot reached by a projected table element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead
variable (y : ChiefJob) (i : Index y)

variable (g : Tape.Element (ambientBoard y i))
def sourceAt : Tape.Element (ambientBoard y i) → Slot y → Slot y := by
  unfold ambientBoard
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  with_reducible_and_instances exact Tape.rowSource y.D y.covers y.main (atRow y i) (slots y) (slotOrder_spec y)

abbrev MovesHere (x : Slot y) := Native.movable y.D y.covers y.main (atRow y i) x

theorem sourceFixed (x : Slot y) (hx : ¬ MovesHere y i x) :
    sourceAt y i g x = x := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have w := Tape.idle y.D y.covers y.main (atRow y i) (slots y) (slotOrder_spec y)
  revert g
  dsimp only [sourceAt,id,ambientBoard]
  with_reducible_and_instances exact fun u => w u x hx

theorem sourceMoves (x : Slot y) (hx : MovesHere y i x) :
    ∃ z : Slot y, ∃ hz : MovesHere y i z,
      g.val.outer (siteOf y i (Native.number y.D y.covers y.main (atRow y i) ⟨x,hx⟩)) =
        siteOf y i (Native.number y.D y.covers y.main (atRow y i) ⟨z,hz⟩) ∧
      sourceAt y i g x = z := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have w := Tape.traced y.D y.covers y.main (atRow y i) (slots y) (slotOrder_spec y)
  revert g
  dsimp only [sourceAt,id,ambientBoard]
  with_reducible_and_instances exact fun u => w u x hx

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
