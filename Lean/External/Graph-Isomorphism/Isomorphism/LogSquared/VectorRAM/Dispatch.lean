module

public import Isomorphism.LogSquared.VectorRAM.Emission
public import GIReduce.Bound.LogSquared.VectorEntry.Price

@[expose] public section

/-! # The installed core search selects the replayed trace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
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


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

variable {h : Host e} {E : Test e} {z : h.extra.Job} {work calls : ℕ}
    (V : Service h.x.F e h.extra h.c h.w h.u work calls)

def Runs (E : Test e) : Prop :=
  ∀ (z : h.extra.Job) (c : WideSplit.Slot h z),
    h.Writes (rule E h) z (V c.job.frame c.job.problem c.job.bounded c.job.sourced
      c.job.roots c.job.reached c.job.localMass (.inr z) (h.P.recall (.inr z)) c.label
      c.mass c.job.pair c.finish c.sound)

open Cost
variable (main : GI.CFSG) {a b m cost fee : ℕ}
    (D : CoreSearch.Installed h.x.F e cost (workFee h.x.j b))
    (stop : TerminalService h.x.F e h.c h.w h.u (workFee h.x.j b) (limit h.x.j m))

abbrev left (h : Host e) := ((vectors h.x.F e).inl (fullAttachments h.x.F e)).trans
  (Stages.remaining (R := h.x.F) (e := e) (hd := h.x.hd))
abbrev right (h : Host e) := ((vectors h.x.F e).inr (fullAttachments h.x.F e)).trans
  (Stages.remaining (R := h.x.F) (e := e) (hd := h.x.hd))

theorem runs (hf : fee ≤ workFee h.x.j b) (ready : Installed (h := h) stop E) :
    Runs (h := h) (bounded (a := a) main (left h) (right h) fee hf D.run stop) E := by
  intro z c
  have eq := (D.exact c.job.frame c.job.problem c.job.bounded c.job.roots c.job.reached).1
  dsimp only [bounded,VectorEntry.dispatch]
  apply Host.Writes.widen
  apply Host.Writes.charge
  split
  · rename_i s hs
    exact terminal c stop ready s (eq.symm.trans hs)
  · rename_i r hr
    apply Host.Writes.widen
    let s : WideSplit.Scene := ⟨main,e,h,z,c,fee,r,eq.symm.trans hr⟩
    exact s.captures (rule E h) ⟨s.parent,rfl,Route.block s rfl⟩

end GI.LogSquared.Wide.Wire.Payload.Motion
end
