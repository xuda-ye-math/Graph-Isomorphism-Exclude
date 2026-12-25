module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPinnedDigit
public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellRegions
public import Isomorphism.LogSquared.CoordinateRAM.PointActionActiveSlot

@[expose] public section

/-! # Transfer the retained coefficient identity to a job on the ambient board -/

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

abbrev LargeSlot := (Native.original y.D y.covers y.main (atRow y i)).Big

abbrev LargeWidth (j : LargeSlot y i) :=
  Tape.activeWidth y.D y.covers y.main (atRow y i) j.val

def largeValue : Tape.Element (ambientBoard y i) → ∀ j : LargeSlot y i,
    Fin (LargeWidth y i j) → Fin (LargeWidth y i j) → y.N.powerBase.K := by
  unfold ambientBoard
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  with_reducible_and_instances exact Tape.retainedValue y.D y.covers y.main (atRow y i) (slots y)

theorem gridDigit (g : Tape.Element (ambientBoard y i)) (x : (tensorGrid y i g).X)
    (hx : Retained y i (gridSlot y i g x)) :
    let z := tensorGrid y i g
    ∀ (r : Fin (z.width x)) (s : Fin (z.width (z.origin x))),
      ∃ j : LargeSlot y i, Sum.inl j.val = gridSlot y i g x ∧
      ∃ u v : Fin (LargeWidth y i j), u.val = r.val ∧ v.val = s.val ∧
        z.value x r s = largeValue y i g j u v := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have t := Tape.rowDigit y.D y.covers y.main (atRow y i) (slots y) (slotOrder_spec y)
  revert g
  dsimp only [tensorGrid,gridSlot,id,ambientBoard,Retained,MovesHere,ScalarSlot,largeValue]
  with_reducible_and_instances exact t

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
