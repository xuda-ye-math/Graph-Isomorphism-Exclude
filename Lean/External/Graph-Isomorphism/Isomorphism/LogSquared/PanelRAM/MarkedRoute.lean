module

public import Isomorphism.LogSquared.PanelRAM.Wrapped
public import Isomorphism.LogSquared.PanelRAM.Marked

@[expose] public section

/-! # The first comparison uses the displayed marked chart -/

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

set_option Elab.async false
set_option maxHeartbeats 2300000

def route (s : Stages.markedStart v caller w c) : Visit h main := by
  refine ⟨orbit h v,a,w,c,budget,one,?_⟩
  dsimp only [Location.Start,Location.first,Location.go,orbit]
  dsimp only [Stages.markedStart] at s
  exact s

end GI.LogSquared.Wide.Wire.Payload.Panel
end
