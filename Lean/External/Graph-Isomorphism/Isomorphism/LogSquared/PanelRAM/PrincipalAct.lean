module

public import Isomorphism.LogSquared.PanelRAM.Wrapped
public import Isomorphism.LogSquared.PanelRAM.PrincipalMatch
public import Isomorphism.LogSquared.PanelRAM.Mass

@[expose] public section

/-! # Reconcile the principal mass display before replaying its transcript -/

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
variable (v : Wide.Principal.Packet h.x.F e h.x.hd)
    (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (hy : v.item.task.LinearFits v.frame v.item.inside v.live y)
    (path : Track.Reaches h.x.F e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (hb : Stages.ProbeValid v b)
variable (main : GI.CFSG) (a w c : ℕ)
    (budget : Track.returnCost h.x.j e a + h.fee + h.fee ≤ w) (one : 1 ≤ c)

local notation "key" => Sum.inr (Sum.inl (Stages.replace v (LinearSolver.QuestionOver.preliminary b y hy) path))
local notation "caller" => h.P.recall (Sum.inr key)

set_option maxHeartbeats 3300000 in
theorem principal_act (start : Stages.linearStart (X := VectorEntry.extra h.x.F e) v b y hy path caller w c)
    (ok : ∀ hs, (start hs).body =
      (Selected.linear (X := VectorEntry.extra h.x.F e) main h.U h.T h.fee v b y hy path caller hb hs).body) :
    h.Writes (rule main h) key
      (Stages.linearAction (X := VectorEntry.extra h.x.F e) v b y hy path caller h.fee
        (Stages.stamped (X := VectorEntry.extra h.x.F e) v b y hy path caller main h.U.reserve a h.fee budget one hb start)) := by
  have hp := Visit.posted_as _ (v.item.task.total_mass v.frame).symm
    (placed_probe h v b y hy path hb main a w c budget one start ok)
  dsimp only [Visit.plans,Visit.t,Location.setting,Location.go,enter,probe,Setting.ofCut] at hp
  dsimp only [Host.Writes,Stages.linearAction,Stages.charge,Stages.stageAction,Stages.Plan.action,
    Stages.stamped,id,atJob,Stages.replace,LinearPlay.packet,LinearPlay.payload]
  dsimp only [Setting.X,Jobs.ChartRAM.Query.ofChart,Jobs.ChartRAM.Query.word,Jobs.chartPacket] at hp ⊢
  exact hp

end GI.LogSquared.Wide.Wire.Payload.Panel
end
