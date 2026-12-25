module

public import Isomorphism.LogSquared.RelativeRAM.Series.Trial

@[expose] public section

/-! # Expanding trial and matrix calls in the solver's enumeration order -/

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

variable {x : Fiber} {m : ℕ}

theorem gather_log (call : Fin m → x.X.Program x.Value) :
    x.X.log (VisibleTable.gather x.D x.fee call) =
      (List.finRange m).flatMap (fun i => x.X.log (call i)) := by
  simp only [Sweep.Port.log,events,VisibleTable.gather,Query.requests,Query.requests_bind,
    List.append_nil,Tables.Collect.requests,List.flatMap_assoc]

theorem matrix_log (call : Fin m → Fin m → x.X.Program x.Value) :
    x.X.log (Series.matrix call) =
      (Tables.Layer.pairs m).flatMap (fun ij => x.X.log (call ij.1 ij.2)) := by
  simp only [Sweep.Port.log,events,Series.matrix,Query.requests_bind,Query.requests,
    List.append_nil,Tables.Collect.requests,List.flatMap_assoc]

namespace Section
variable {x : Fiber} (v : Section x)

variable (a : Fin v.p.count) (g : x.H)
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

abbrev trials (ha : v.abelian) :=
  (List.finRange v.L.reps.length).flatMap fun i => v.trialCalls a g i main he r hd ha

theorem visit_yes (ha : v.abelian) :
    v.visit main he r hd a g =
      VisibleTable.gather x.D x.fee (fun i => v.trial a g i main he r hd ha) := by
  unfold visit VisibleTable.visit
  dsimp only
  rw [dite_eq_left ha]
  rfl

theorem trials_ledger (ha : v.abelian) :
    Ledger main he r hd v.node (x.X.log (v.visit main he r hd a g))
      (v.radix * v.cost v.radix) (v.trials a g main he r hd ha) := by
  rw [v.visit_yes a g main he r hd ha,gather_log]
  have h := Ledger.batch (List.finRange v.L.reps.length)
    (fun i => v.trial_ledger a g i main he r hd ha)
  rw [show (List.finRange v.L.reps.length).length = v.radix from
    List.length_finRange.trans (v.width ha).symm] at h
  exact h

end Section

end GI.LogSquared.Wide.Wire.RelativeCascade
end
