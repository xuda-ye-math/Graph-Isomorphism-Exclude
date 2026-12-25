module

public import Isomorphism.LogSquared.TowerRAM.PanelRun

@[expose] public section

/-! # The first charge changes neither requested answers nor their order -/

noncomputable section
set_option autoImplicit false
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
open GI.LogSquared.Affine (Marker)

namespace Grid
variable {t : Setup} (u : Grid t) (i j : u.nodes)


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
variable (ht : u.H.Exact) (m : ℕ) (ord : u.q.task.Ordered)


variable (hi : u.q.Inside (u.H.partSlice (some false)) u.H.leftover)
    (hq : Equations.Hard u.q 0)

abbrev offered :=
  Active.tables (k := 0) t.main t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak
    (Top.installed t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.hr t.hd t.cov t.pol u.hwid)
    u.H u.hs ht u.hg u.q hi u.ha hq u.z u.hn

theorem charged_body :
    (u.offered ht hi hq).body = Query.charge t.fee (u.run ht) := by
  dsimp only [offered,Active.tables,Active.priced,Active.First.charge,Active.first,
    OrbitCell.install,Top.installed,run,cells,Cell.leaf]
  rfl

set_option maxHeartbeats 900000 in
theorem paid_panel (good : ∀ q, Wide.valid q (t.port.f q)) :
    Panel.Result t.port (u.source ht m ord)
      (t.port.output (u.offered ht hi hq).body).val.1 rfl t.main t.e
      (t.port.log (u.offered ht hi hq).body) (t.port.output (u.offered ht hi hq).body).val.2 := by
  rw [u.charged_body ht hi hq]
  have k := u.panel ht m ord good
  simp only [Sweep.Port.output,Sweep.Port.log,Feedback.events,Query.requests,Query.run] at k ⊢
  exact k

end Grid
end GI.LogSquared.Wide.Wire.TowerPlay
end
