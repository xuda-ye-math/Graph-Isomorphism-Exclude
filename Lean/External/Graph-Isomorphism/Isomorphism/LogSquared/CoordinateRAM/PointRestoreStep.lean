module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDirect
public import Isomorphism.LogSquared.CoordinateRAM.PointPairSupply
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreLists
public import Isomorphism.LogSquared.CoordinateRAM.PointLightAnchors

@[expose] public section

/-! # Apply the chart allowance to every reached trial correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

open PointBoard.Correction GI.RAM.ShortRead

variable (t : ∀ i, (x i).upper) (z : ∀ i, GeneratorCoset (x i).fixedGroup)

theorem trialFromKernel
    (a : Acts s Γ) (f : Arithmetic s Γ) (v : Seeds s Γ)
    (c : CoverTests Γ x) (p : JobTape.PreparedRow Γ x r) (width : Num Γ r)
    (W : JobTape.Room Γ r) (cap : Correction.Allowance Γ x)
    (ht : Scan.Table Γ (fun i => (x i).faithfulAction (t i)))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hk : PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (Correction.perm z i))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction ((d i).correction (t i) (z i))) := by
  have hs := Correction.solvable (fun i => (d i).layout) (fun i => (s i).main) z
    c.toLengths p.room W width (CutRow.marks c) hz
  have hl := Correction.lists (fun i => (d i).layout) (fun i => (s i).main) z
    c.toLengths.total cap hz hk hs
  have answer := solveTrial s t z a f v c.toLengths.total ht hz hl hs
  apply Word.congr answer
  intro i
  rw [(s i).correction]

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
