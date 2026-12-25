module

public import Isomorphism.LogSquared.PanelRAM.Ready
public import Isomorphism.LogSquared.PanelRAM.PrincipalAct

@[expose] public section

/-! # A reachable probe selects the live preliminary program -/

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

open Cost
open Stages hiding Services
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {main : GI.CFSG} {h : Host e} {a b m : ℕ} {S : Services h a b m}
    (r : Ready main h S) (hf : h.fee ≤ workFee h.x.j b)
include r

set_option maxHeartbeats 1900000 in
theorem Ready.principal (v : Wide.Principal.Packet h.x.F e h.x.hd)
    (t : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (hy : v.item.task.LinearFits v.frame v.item.inside v.live y)
    (p : Track.Reaches h.x.F e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (hb : ProbeValid v t) :
    let z : h.extra.Job := .inr (.inl (Stages.replace v (.preliminary t y hy) p))
    h.Writes (rule main h) z (localJob main h hf S z) := by
  intro z
  let u := Stages.replace v (.preliminary t y hy) p
  let g := h.P.recall (.inr z)
  let start := fun hb hs => (S.panel u t y hy p g hb hs).price (matchingRoom (e := e) (a := a)) le_rfl
  have body := principal_act h u t y hy p hb main a (stageWork h.x.j e a b) (limit h.x.j m)
      (ordinaryRoom hf) oneCall (start hb) (r.panel u t y hy p g hb)
  have eq := history_eq (X := VectorEntry.extra h.x.F e) u t y hy p g main h.U.reserve a h.fee
    (ordinaryRoom hf) (oneCall (m := m)) start hb
  have goal := (congrArg (fun t' => h.Writes (rule main h) z
    (linearAction (X := VectorEntry.extra h.x.F e) u t y hy p g h.fee t')) eq).mpr body
  dsimp only [localJob,Stages.install,Stages.extra,z,Stages.replace]
  exact goal.widen h (workRoom (e := e) (a := a) hf) (callsRoom (e := e) (m := m))

end GI.LogSquared.Wide.Wire.Payload.Panel
end
