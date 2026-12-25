module

public import Isomorphism.LogSquared.CoordinateRAM.PointJobCaps

@[expose] public section

/-! # Pass the concrete row data to any chart with the same board -/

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
open PointBoard PointBoard.BranchPlan

structure PreparedRow (Γ : Formula.Context α) (x : α → PointBoard) (w : α → ℕ) : Prop where
  tests : Names Γ x
  room : HasRoom Γ x
  bound : Num Γ (fun i => limit (w i) (level (x i).u))
  cap : ∃ m, Num Γ m ∧ ∀ i, (x i).costNames ≤ m i

theorem PreparedRow.render {x : α → PointBoard} {w : α → ℕ}
    [∀ i, Fintype (x i).I] (p : PreparedRow Γ x w) (d : ∀ i, (x i).BranchPlan (w i))
    (s : PermList Γ (fun i => ((x i).D.raised (x i).s).map (x i).fullAction))
    (c : ReadsCells d Γ) (f : ReadsCorrection d Γ) :
    Word Γ (fun i => Solvable.reply (x i).faithfulAction (d i).result) := by
  obtain ⟨m,hm,hb⟩ := p.cap
  exact BranchPlan.render d p.tests p.room p.bound c f hm hb s

include h hr in
theorem prepare {x : α → PointBoard}
    (e : ∀ i, (branch (y i) (r i)).board = x i) (l : Lengths Γ x) :
    PreparedRow Γ x (fun i => width (y i)) := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext e).symm
  exact ⟨names h r hr l, places h r, limitRead h r,
    ⟨_,upperRead h,fun i => nameUpper (y i) (r i)⟩⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
