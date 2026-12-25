module

public import Isomorphism.LogSquared.CoordinateRAM.PointLift
public import Isomorphism.LogSquared.CoordinateRAM.PointTest
public import Isomorphism.LogSquared.CoordinateRAM.PointWire

@[expose] public section

/-! # Each generator tested in a row is read from the original cut -/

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

namespace JobTape

theorem lifted (y : ChiefJob) (i : Index y) :
    (branch y i).images y.act = cutRows y i := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have w := Tape.chosen_images y.D y.covers y.main (atRow y i) (slots y) y.act
  dsimp only [branch,Tape.sourceMoves,cutRows,rowGens,rowAct,restriction,family,
    Native.original,Native.row] at w ⊢
  with_reducible_and_instances exact w

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

variable (u : PermList Γ (fun i => cutRows (y i) (r i)))

include h u in
theorem sourceTable (j : ∀ i, Fin (branch (y i) (r i)).board.s.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (y i).act ((branch (y i) (r i)).source (j i))) := by
  apply PositionTape.Branch.table (b := fun i => branch (y i) (r i))
    (fun i => (y i).act) h.data.degree _ j hj
  simpa only [lifted] using u

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
