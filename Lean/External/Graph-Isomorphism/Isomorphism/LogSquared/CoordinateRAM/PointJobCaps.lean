module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameJobs
public import Isomorphism.LogSquared.CoordinateRAM.PointBranchResult

@[expose] public section

/-! # Supply the concrete row bounds for the ordered branch computation -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

open GI.LogSquared.Positions.Mixed (limit level)
abbrev width (z : ChiefJob) := Cutoff.width z.d z.N.action.weight

theorem nameUpper (z : ChiefJob) (i : Index z) :
    (branch z i).board.costNames ≤ upper z :=
  ((branch z i).nameCap (slots z)).trans (allowance_le z)

def HasRoom (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i

include h

theorem places : HasRoom Γ (fun i => (branch (y i) (r i)).board) := by
    have w : Num Γ (fun i => (branch (y i) (r i)).z.N.action.weight) := by
      dsimp only [branch,Tape.chosenBranch,Branch.scan,Tape.input]
      with_reducible_and_instances exact weight_num h
    exact Branch.placeCap (b := fun i => branch (y i) (r i)) w

theorem limitRead :
    Num Γ (fun i => limit (width (y i)) (level (branch (y i) (r i)).board.u)) := by
  have a := threshold_num h
  have b := (Num.const Γ 32).mul (Cap.log_num (h.degree.add (Num.const Γ 2)))
  have w : Num Γ (fun i => width (y i)) :=
    (a.iteLe b b a).congr fun _ => (max_def ..).symm
  have u := Num.const Γ 64
  have v := (Num.const Γ 129).mul (Cap.log_num ((weight_num h).add (Num.const Γ 2)))
  have slotsRead : Num Γ (fun i => Cutoff.slots (y i).N.action.weight) :=
    (u.iteLe v v u).congr fun _ => (max_def ..).symm
  exact PointBoard.readLimit (x := fun i => (branch (y i) (r i)).board) w slotsRead

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
