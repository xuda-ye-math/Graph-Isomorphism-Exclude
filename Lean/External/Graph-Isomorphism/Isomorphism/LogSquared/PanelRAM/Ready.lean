module

public import Isomorphism.LogSquared.PanelRAM.Wrapped

@[expose] public section

/-! # The two comparison fields of an installed chart service -/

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
variable (main : GI.CFSG) (h : Host e) {a b m : ℕ}
abbrev Services (a b m : ℕ) :=
  Stages.Services h.x.F e h.x.hd (VectorEntry.extra h.x.F e) h.c h.w h.u a b m

structure Ready (S : Services h a b m) : Prop where
  mark : ∀ v g hs, (S.mark v g hs).body = (Selected.marked main h.U h.T h.fee v g hs).body
  panel : ∀ v t y hy p g hb hs, (S.panel v t y hy p g hb hs).body =
    (Selected.linear main h.U h.T h.fee v t y hy p g hb hs).body

abbrev localJob (hf : h.fee ≤ workFee h.x.j b) (S : Services h a b m) (z : h.extra.Job) :=
  Stages.install main h.U.reserve h.fee hf S z (h.P.recall (.inr z))

end GI.LogSquared.Wide.Wire.Payload.Panel
end
