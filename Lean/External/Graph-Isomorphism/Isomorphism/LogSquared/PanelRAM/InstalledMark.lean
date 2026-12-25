module

public import Isomorphism.LogSquared.PanelRAM.Ready
public import Isomorphism.LogSquared.PanelRAM.MarkedAct

@[expose] public section

/-! # The installed marked branch only widens the recorded action -/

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

set_option maxHeartbeats 1600000 in
theorem Ready.marked (v : Active.Packet h.x.F e h.x.hd) :
    h.Writes (rule main h) (.inl v) (localJob main h hf S (.inl v)) := by
  let g := h.P.recall (.inr (.inl v))
  exact (marked_act h v main a (stageWork h.x.j e a b) (limit h.x.j m)
    (ordinaryRoom hf) oneCall (fun hs => (S.mark v g hs).price matchingRoom le_rfl)
    (r.mark v g)).widen h (workRoom (e := e) (a := a) hf) (callsRoom (e := e) (m := m))

end GI.LogSquared.Wide.Wire.Payload.Panel
end
