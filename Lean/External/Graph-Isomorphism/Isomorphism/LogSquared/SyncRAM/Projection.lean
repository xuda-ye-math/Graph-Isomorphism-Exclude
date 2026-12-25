module

public import Isomorphism.LogSquared.PayloadRAM.Channels
public import Isomorphism.LogSquared.LinearRAM.HeadCall
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Packet
public import GIReduce.Bound.LogSquared.Synchronized.Install

@[expose] public section

/-! # The first attachment query is exactly a head table with a compressed return -/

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

structure Visit (h : Host e) (_main : GI.CFSG) where
  a : FullAttachment h.x.F e
  gate : a.gate

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (v : Visit h main)

abbrev q := attachmentQuery v.a
abbrev request := v.q.word
abbrev raw := v.a.project v.gate main h.U h.T h.fee
abbrev projected := h.port.output v.raw
abbrev frontLog := h.port.log v.raw
abbrev frontWord := GI.RAM.ShortRead.Pullback.reply v.a.projectedTop.action v.projected

theorem correct : v.a.projectedGood v.projected :=
  v.a.project_correct v.gate main h.U h.T h.fee h.f (h.checks v.raw)

def head : LinearPlay.Head h.port := by
  let D := Equations.head v.a.projectedTop (Early.letters h.x.F)
  have ok := v.a.fits v.gate main h.U
  exact ⟨_,_,v.a.projectedTop,v.a.projectedTable v.gate,ok,
    (Selected.capacity main v.a.visible_reached h.U le_rfl).fits D _ ok⟩

theorem first_log : h.port.log v.head.call = v.frontLog := by
  unfold frontLog raw FullAttachment.project
  change _ = h.port.log ((v.a.table v.gate main h.U h.T).body.bind
    (fun b => .done (GI.Tables.shrink v.a.projectedTop b)))
  rw [Sweep.Port.log_bind]
  exact (List.append_nil _).symm

theorem first_result :
    GI.Tables.shrink v.a.projectedTop (h.port.output v.head.call) = v.projected := by
  unfold projected raw FullAttachment.project Sweep.Port.output
  rw [GI.Query.run,GI.Query.run_bind]
  rfl

end Visit

end GI.LogSquared.Wide.Wire.Payload.Joint
end
