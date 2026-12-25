module

public import Isomorphism.LogSquared.PanelRAM.Schedule

@[expose] public section

/-! # A chart transcript exposes the selected comparison and its return value -/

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

abbrev chosen :=
  Selected.first z.y.C z.y.r z.y.M z.y.q z.y.gate z.y.go z.y.cut.toValid z.y.moves
    z.y.onto z.y.uniform z.y.geometry.rows z.y.gamma z.y.U z.y.B z.y.data.generated
    z.y.adm main z.y.reach h.U h.T h.fee z.y.normalized

def Aligned : Prop := ∀ hs, (z.first hs).body = (z.chosen hs).body

theorem match_body (a : z.Aligned) (hs : z.y.C.selected = true) (t : Test z.y.H) :
    (z.t.piece (.matching t)).body = (z.chosen hs).body := by
  rw [← a hs]
  change (Stages.firstOnChart z.y.C z.y.q z.y.gate z.y.go z.work z.calls z.y.first z.first t).body = _
  simp only [Stages.firstOnChart,dite_eq_left hs]

end Visit

def rule (main : GI.CFSG) (h : Host e) : Stack.Rule := fun input l output =>
  ∃ z : Visit h main, z.Aligned ∧ ∃ s : z.Schedule,
    input = z.y.setting.X.word ∧ l = s.script ∧ output = z.response

end GI.LogSquared.Wide.Wire.Payload.Panel
end
