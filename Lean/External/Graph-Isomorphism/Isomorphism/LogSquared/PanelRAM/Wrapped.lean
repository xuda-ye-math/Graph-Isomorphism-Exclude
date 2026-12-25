module

public import Isomorphism.LogSquared.PanelRAM.Rule
public import Isomorphism.LogSquared.PayloadRAM.Pieces

@[expose] public section

/-! # The chart reply is packed after its last read; packing asks no further questions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Panel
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
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (z : Visit h main)

namespace Schedule
variable {z} (s : z.Schedule)

theorem wrap (fee : ℕ) {Y : Type} (post : z.answers → Y) :
    Local.Capture h.W h.P h.f z.y.node (.charge fee (z.t.body.bind (fun y => .done (post y))))
      (z.t.visits h.f) s.script := by
  simp only [Local.Capture,GI.Query.requests,GI.Query.requests_bind,List.append_nil]
  exact s.captured

theorem result (fee : ℕ) {Y : Type} (post : z.answers → Y) (write : Y → List Bool)
    (hw : ∀ a, write (post a) = GI.RAM.ShortRead.Pullback.reply z.y.H.subtype (z.y.C.packed a)) :
    write (GI.Query.run h.f (.charge fee (z.t.body.bind (fun y => .done (post y))))) = z.response := by
  simp only [GI.Query.run,GI.Query.run_bind,hw,z.actual]

end Schedule

def Posted :=
  ∃ l, Local.Capture h.W h.P h.f z.y.node
    (.charge h.fee (z.t.body.bind fun a => .done (z.y.C.packed a))) (z.t.visits h.f) l ∧
    rule main h z.y.setting.X.word l
      (Jobs.chartReply z.y.C (GI.Query.run h.f (.charge h.fee
        (z.t.body.bind fun a => .done (z.y.C.packed a)))))

theorem posted (ok : z.Aligned) : z.Posted := by
  obtain ⟨s⟩ := z.scheduled
  exact ⟨s.script,s.wrap h.fee z.y.C.packed,z,ok,s,rfl,rfl,
    Schedule.result (z := z) h.fee z.y.C.packed (Jobs.chartReply z.y.C)
      (fun _ => z.y.setting.reply_eq _)⟩

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
