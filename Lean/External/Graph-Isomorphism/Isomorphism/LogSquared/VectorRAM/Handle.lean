module

public import Isomorphism.LogSquared.VectorRAM.Ready
public import Isomorphism.LogSquared.VectorRAM.Recursive

@[expose] public section

/-! # A shared terminal solver supplies all three vector entry points -/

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

open Cost
variable (main : GI.CFSG) {h : Host e} {a b m cost : ℕ}
    (D : CoreSearch.Installed h.x.F e cost (workFee h.x.j b))
    (stop : TerminalService h.x.F e h.c h.w h.u (workFee h.x.j b) (limit h.x.j m))

theorem handle {H : Test e} (ok : Installed (h := h) stop H)
    {S : Panel.Services h a b m} {hf : h.fee ≤ workFee h.x.j b}
    (r : Ready hf S (bounded (a := a) main (left h) (right h) h.fee hf D.run stop))
    (z : h.extra.Job) (hz : eligible h.x.F e h.x.hd z)
    (hk : (atJob z).kind = .vector) :
    h.Writes (rule H h) z (Panel.localJob main h hf S z) :=
  r.handle (runs (a := a) main D stop hf ok) main z hz hk

end GI.LogSquared.Wide.Wire.Payload.Motion
end
