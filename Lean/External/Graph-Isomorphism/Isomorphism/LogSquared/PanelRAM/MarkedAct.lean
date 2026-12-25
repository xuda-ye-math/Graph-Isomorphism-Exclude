module

public import Isomorphism.LogSquared.PayloadRAM.Pieces
public import Isomorphism.LogSquared.PanelRAM.Wrapped
public import Isomorphism.LogSquared.PanelRAM.MarkedMatch

@[expose] public section

/-! # Replay the transcript of an orbit question including its final packing -/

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

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types
open GI.Abelian.Types.Masking GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Types
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable (h : Host e)
variable (v : Active.Packet h.x.F e h.x.hd)
variable (main : GI.CFSG) (a w c : ℕ)
    (budget : Track.returnCost h.x.j e a + h.fee + h.fee ≤ w) (one : 1 ≤ c)

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
local notation "caller" => h.P.recall (Sum.inr (Sum.inl v))

set_option maxHeartbeats 3200000 in
theorem marked_act (start : Stages.markedStart (X := VectorEntry.extra h.x.F e) v caller w c)
    (ok : ∀ hs, (start hs).body = (Selected.marked (X := VectorEntry.extra h.x.F e) main h.U h.T h.fee v caller hs).body) :
    h.Writes (rule main h) (.inl v)
      (Stages.markedAction (X := VectorEntry.extra h.x.F e) v caller h.fee (Stages.orbit (X := VectorEntry.extra h.x.F e) v caller main h.U.reserve a h.fee
        budget one start)) := by
  have hp := Visit.posted _ (placed h v main a w c budget one start ok)
  dsimp only [Visit.Posted,Visit.t,Location.setting,Location.go,route,orbit,Setting.ofCut] at hp
  dsimp only [Host.Writes,Stages.markedAction,Stages.charge,Stages.stageAction,Stages.Plan.action,
    Stages.orbit,atJob,MarkedChart.packet,MarkedChart.payload]
  dsimp only [Setting.X,Jobs.ChartRAM.Query.ofChart,Jobs.ChartRAM.Query.word,Jobs.chartPacket,
    MarkedChart.basis,Active.Packet.numbered] at hp ⊢
  exact hp

end GI.LogSquared.Wide.Wire.Payload.Panel
end
