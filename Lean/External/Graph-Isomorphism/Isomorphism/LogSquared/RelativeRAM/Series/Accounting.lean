module

public import Isomorphism.LogSquared.RelativeRAM.Series.Parent

@[expose] public section

/-! # Whole-schedule visit bound including the last parent call -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

namespace Section
variable {x : Fiber} (v : Section x)

theorem stage_price :
    1 + (v.p.count^2 * (v.radix * v.cost v.radix) + v.cost v.p.count) ≤ v.node.fuel := by
  have h₂ := le_trans (by decide : 2 ≤ 16) (minimum x)
  have h := charge_stage v.radix v.tail.depth h₂ v.pos v.p.count_le
    (coefficient_positive v.tail.sizes)
  simp only [node,Node.fuel,Chain.step_coefficient,Chain.depth]
  apply le_trans _ h
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

theorem valid : Valid main he r hd v.node (v.calls main he r hd) := by
  have h := (v.matrix_ledger main he r hd).append
    (Ledger.one (main := main) (he := he) (r := r) (hd := hd) (v.upper_ok main he r hd))
  exact ⟨h.exactLog.trans (v.log main he r hd).symm,h.down,
    (Nat.add_le_add_left h.bound 1).trans v.stage_price⟩

end Section

def actual (main : GI.CFSG) (r : Rates) : Routines main r :=
  fun _ he hd => ⟨fun v => v.calls main he r hd,fun v => v.valid main he r hd⟩

theorem affine {main : GI.CFSG} {r : Rates} (run : SectionRuns (actual main r)) :
    LinearRuns main r :=
  of_sections _ run

end GI.LogSquared.Wide.Wire.RelativeCascade
end
