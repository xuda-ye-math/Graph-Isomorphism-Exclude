module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRoster

@[expose] public section

/-! # Pay for a square of the actual cutoff width from the chart scale -/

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

def Room (Γ : Formula.Context α) (r : α → ℕ) : Prop :=
  ∃ m, Num Γ m ∧ ∀ i, 2^(r i ^ 2) ≤ m i

theorem Room.pull {r : α → ℕ} (h : Room Γ r) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (j : Inclusion Γ Δ e) : Room Δ (r ∘ e) := by
  obtain ⟨_,hm,mb⟩ := h
  exact ⟨_,hm.weaken j,fun i => mb (e i)⟩

include h

theorem widthRead : Num Γ (fun i => width (y i)) := by
  have a := threshold_num h
  have b := (Num.const Γ 32).mul (Cap.log_num (h.degree.add (Num.const Γ 2)))
  exact (a.iteLe b b a).congr fun _ => (max_def ..).symm

set_option exponentiation.threshold 1024 in
theorem squareRoom : Room Γ (fun i => width (y i)) := by
  have v := (Cap.fixed_power h.scale 1024).mul
    (Cap.fixed_power ((weight_num h).add (Num.const Γ 2)) 770)
  refine ⟨_,v,fun i => ?_⟩
  have q := Cutoff.expense (y i).d (y i).N.action.weight
  rw [LogSquaredBudget,Nat.mul_comm 1024,pow_mul] at q
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _)).trans q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
