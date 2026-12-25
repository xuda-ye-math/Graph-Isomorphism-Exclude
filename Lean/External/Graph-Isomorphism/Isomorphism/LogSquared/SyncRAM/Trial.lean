module

public import Isomorphism.LogSquared.SyncRAM.First
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Present

@[expose] public section

/-! # Make the synchronized roster visible as a masked chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (v : Visit h main)

open GI.Faithful.Ordinary.Frame.Enumeration

theorem ordered : (v.q.C v.gate).rows.Nodup := by
  rw [v.q.rowOrder v.gate]
  exact List.nodup_ofFn.mpr v.q.orderIndex.symm.injective

abbrev factors := v.q.child.problem.baseFactors v.q.a.system v.q.a.base v.q.child.pair
abbrev supported := v.q.child.problem.baseView_supported v.q.a.system v.q.a.base v.q.child.pair
abbrev kernels := v.q.child.problem.roster_hidden v.q.a.system v.q.a.base v.q.a.relations
  v.gate.2 v.q.child.pair

theorem clipped : (v.q.C v.gate).EmptyClip :=
  (v.q.roster v.gate).empty_clip v.q.rowView

end Visit

end GI.LogSquared.Wide.Wire.Payload.Joint
end
