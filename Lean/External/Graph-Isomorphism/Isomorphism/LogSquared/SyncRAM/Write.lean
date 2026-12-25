module

public import Isomorphism.LogSquared.SyncRAM.Suffix

@[expose] public section

/-! # Concatenate the projected table and its actual continuation in machine order -/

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

variable (b : Budget h)

abbrev action := v.a.action main h.x.hd h.U h.T b.a h.fee
  b.ordinary b.room b.one b.count v.go

theorem written : h.Writes (rule main h) v.key (v.action b) := by
  unfold action
  erw [v.a.action_eq v.gate main h.x.hd h.U h.T b.a h.fee b.ordinary b.room b.one b.count v.go]
  obtain ⟨s,hs,ok⟩ := v.suffix b v.projected
  let p := v.raw.bind (fun a => (v.follow b a).body)
  have first : Local.Capture h.W h.P h.f v.node v.raw [] v.frontLog :=
    Local.Capture.external _
  have record := Local.Capture.bind (fun a => (v.follow b a).body) first hs
  refine ⟨v.frontLog ++ s,record,v,b,s,v.result b v.projected,ok,rfl,rfl,?_⟩
  change v.response (p.run h.f) = _
  unfold p
  erw [GI.Query.run_bind]
  rfl

end Visit

end GI.LogSquared.Wide.Wire.Payload.Joint
end
