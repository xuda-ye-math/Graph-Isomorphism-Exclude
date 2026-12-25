module

public import Isomorphism.LogSquared.PanelRAM.InstalledMark
public import Isomorphism.LogSquared.PanelRAM.InstalledProbe

@[expose] public section

/-! # Only the orbit and reachable preliminary jobs bear the chart tag -/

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

set_option maxHeartbeats 1350000 in
theorem Ready.cover (z : h.extra.Job) (hz : VectorEntry.eligible h.x.F e h.x.hd z)
    (hk : (atJob z).kind = .chart) :
    h.Writes (rule main h) z (localJob main h hf S z) := by
  rcases z with v | v | v
  · exact r.marked hf v
  · rcases v with ⟨g,F,he,ord,ext,it,hi,live,q,p⟩
    let v : Wide.Principal.Packet h.x.F e h.x.hd := ⟨g,F,he,ord,ext,it,hi,live,q,p⟩
    cases q with
    | compare _ _ _ => contradiction
    | probe _ => contradiction
    | preliminary t y hy => exact r.principal hf v t y hy p hz.2
  · cases v <;> contradiction

end GI.LogSquared.Wide.Wire.Payload.Panel
end
