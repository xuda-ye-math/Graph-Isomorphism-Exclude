module

public import Isomorphism.LogSquared.PanelRAM.Wrapped
public import Isomorphism.LogSquared.GuardRAM.Cast

@[expose] public section

/-! # Packing is unchanged by the total weight identity -/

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

abbrev plans (m : ℕ) := Stages.handlers z.y.C z.y.r z.y.M z.y.q z.y.gate z.y.go m z.work z.calls

theorem posted_as {m : ℕ} (eq : m = total z.y.v) (ok : z.Aligned) :
    let t := Eq.mpr (congrArg z.plans eq) z.t
    ∃ l, Local.Capture h.W h.P h.f z.y.node
      (.charge h.fee (t.body.bind fun a => .done (z.y.C.packed a))) (t.visits h.f) l ∧
      rule main h z.y.setting.X.word l
        (Jobs.chartReply z.y.C (GI.Query.run h.f (.charge h.fee
          (t.body.bind fun a => .done (z.y.C.packed a))))) := by
  subst m
  exact z.posted ok

end Visit

end GI.LogSquared.Wide.Wire.Payload.Panel
end
