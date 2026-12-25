module

public import Isomorphism.LogSquared.SyncRAM.Play
public import Isomorphism.LogSquared.PanelRAM.Ready

@[expose] public section

/-! # Only a genuinely reached attachment needs the gated comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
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
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open Cost
variable {h : Host e} {main : GI.CFSG} {a b m : ℕ} 
variable (S : Panel.Services h a b m)
def Covers : Prop := ∀ (v : FullAttachment h.x.F e), v.gate →
  h.Writes (rule main h) (.inr (.inr (.inr v)))
    (S.rest (.inr v) (h.P.recall (.inr (.inr (.inr (.inr v))))))

theorem handle (hf : h.fee ≤ workFee h.x.j b) (cov : Covers (main := main) S)
    (z : h.extra.Job) (hz : eligible h.x.F e h.x.hd z)
    (hk : (atJob z).kind = .attachment) :
    h.Writes (rule main h) z (Panel.localJob main h hf S z) := by
  rcases z with v | v | v
  · contradiction
  · rcases v with ⟨g,F,he,ord,ext,it,hi,live,q,p⟩
    cases q <;> contradiction
  · cases v with
    | inl _ => contradiction
    | inr a => exact cov a hz.2

theorem paid (v : FullAttachment h.x.F e) (gate : v.gate) {i w c : ℕ}
    (budget : Track.returnCost h.x.j e i + h.fee + h.fee ≤ w)
    (room : Selected.cost (Early.degree h.x.j e) h.fee h.work ≤ w)
    (one : 1 ≤ c) (count : Focused.Route.count (Early.degree h.x.j e) (Early.degree h.x.j e)
      h.calls ≤ c) :
    h.Writes (rule main h) (.inr (.inr (.inr v)))
      (v.action main h.x.hd h.U h.T i h.fee budget room one count
        (h.P.recall (.inr (.inr (.inr (.inr v)))))) :=
  (Visit.written (h := h) (main := main) ⟨v,gate⟩ ⟨i,w,c,budget,room,one,count⟩)

end GI.LogSquared.Wide.Wire.Payload.Joint
end
