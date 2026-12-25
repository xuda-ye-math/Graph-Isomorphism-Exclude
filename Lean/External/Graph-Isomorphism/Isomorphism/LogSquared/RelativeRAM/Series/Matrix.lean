module

public import Isomorphism.LogSquared.RelativeRAM.Series.Collect

@[expose] public section

/-! # Exact accounting for each aligned pair of parent orbits -/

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

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

def visitCalls (a : Fin v.p.count) (g : x.H) : List Call :=
  let _ := v.K.decideAbelian x.D
  if h : v.abelian then v.trials a g main he r hd h
  else outside (x.X.log (v.visit main he r hd a g))

theorem visit_ledger (a : Fin v.p.count) (g : x.H) :
    Ledger main he r hd v.node (x.X.log (v.visit main he r hd a g))
      (v.radix * v.cost v.radix) (v.visitCalls main he r hd a g) := by
  dsimp only [visitCalls]
  split
  · exact v.trials_ledger a g main he r hd _
  · exact Ledger.emit

def aligned (a b : Fin v.p.count) : List Call :=
  match transporter x.D.base v.p.action a b with
  | none => []
  | some z => v.visitCalls main he r hd a z.rep

theorem aligned_ledger (a b : Fin v.p.count) :
    Ledger main he r hd v.node (x.X.log (v.align main he r hd a b))
      (v.radix * v.cost v.radix) (v.aligned main he r hd a b) := by
  unfold align VisibleTable.align aligned
  cases transporter x.D.base v.p.action a b with
  | none => exact ⟨rfl,by simp,Nat.zero_le _⟩
  | some z => exact v.visit_ledger main he r hd a z.rep

def matrixCalls :=
  (Tables.Layer.pairs v.p.count).flatMap fun ij => v.aligned main he r hd ij.1 ij.2

theorem matrix_ledger :
    Ledger main he r hd v.node (x.X.log (v.grid main he r hd))
      (v.p.count^2 * (v.radix * v.cost v.radix)) (v.matrixCalls main he r hd) := by
  rw [grid,matrix_log]
  have h := Ledger.batch (Tables.Layer.pairs v.p.count)
    (fun ij => v.aligned_ledger main he r hd ij.1 ij.2)
  rw [Tables.Layer.pairs_length] at h
  exact h

end Section

end GI.LogSquared.Wide.Wire.RelativeCascade
end
