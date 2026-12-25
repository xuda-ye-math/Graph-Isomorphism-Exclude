module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixSizePull

@[expose] public section

/-! # Read the row index cap from the same budget as the frame roster -/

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
open GI.LogSquared.Positions.Mixed

theorem capFromPowers {u w : α → ℕ} (a : Num Γ (fun i => 2 ^ u i))
    (b : Num Γ (fun i => 2 ^ (w i ^ 2))) :
    Num Γ (fun i => Chart.rowCap (u i) (w i)) := by
  have p := Cap.fixed_power b 5
  have q := Cap.fixed_power (b.mul (a.mul (Num.const Γ 4))) extra
  apply (p.mul q).congr
  intro i
  unfold Chart.rowCap
  rw [pow_add,Nat.mul_comm 5, pow_mul,Nat.mul_comm extra,pow_mul,
    pow_add 2 ((w i)^2),pow_add 2 (u i)]
  rfl

include h in
set_option exponentiation.threshold 1024 in
theorem rowPrice (r : ∀ i, Index (y i)) :
    Num Γ (fun i => Chart.rowCap (branch (y i) (r i)).board.u (width (y i))) := by
  have v := (Cap.fixed_power h.scale 1024).mul
    (Cap.fixed_power ((weight_num h).add (Num.const Γ 2)) 770)
  have a := Num.const Γ 64
  have b := (Num.const Γ 129).mul (Cap.log_num ((weight_num h).add (Num.const Γ 2)))
  have slotsRead : Num Γ (fun i => Cutoff.slots (y i).N.action.weight) :=
    (a.iteLe b b a).congr fun _ => (max_def ..).symm
  have q := fun i => Cutoff.expense (y i).d (y i).N.action.weight
  apply capFromPowers
  · apply Radix.bounded v (Binary.pow (Binary.ofNum (Num.const Γ 2)) slotsRead)
    intro i
    have e := q i
    rw [LogSquaredBudget,Nat.mul_comm 1024,pow_mul] at e
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans e
  · obtain ⟨_,hm,hb⟩ := squareRoom h
    exact Radix.bounded hm (Binary.pow (Binary.ofNum (Num.const Γ 2))
      (Cap.fixed_power (widthRead h) 2)) hb

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
