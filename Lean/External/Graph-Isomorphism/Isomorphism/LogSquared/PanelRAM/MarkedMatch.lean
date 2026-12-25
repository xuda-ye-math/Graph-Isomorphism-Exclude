module

public import Isomorphism.LogSquared.PanelRAM.MarkedRoute

@[expose] public section

/-! # The marked first step is the selected table comparison -/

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

set_option maxHeartbeats 2400000 in
theorem placed (start : Stages.markedStart v caller w c)
    (ok : ∀ hs, (start hs).body = (Selected.marked main h.U h.T h.fee v caller hs).body) :
    (route h v main a w c budget one start).Aligned := ok

end GI.LogSquared.Wide.Wire.Payload.Panel
end
