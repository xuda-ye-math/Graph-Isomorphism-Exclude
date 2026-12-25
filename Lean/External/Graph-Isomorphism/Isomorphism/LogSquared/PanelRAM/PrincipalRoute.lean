module

public import Isomorphism.LogSquared.PanelRAM.Wrapped
public import Isomorphism.LogSquared.PanelRAM.Principal

@[expose] public section

/-! # The reachable preliminary request determines a chart visit -/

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

set_option Elab.async false
set_option maxHeartbeats 2600000

def enter (hb : Stages.ProbeValid v b) (s : Stages.linearStart v b y hy path caller w c) :
    Visit h main := by
  refine ⟨probe h v b y hy path hb,a,w,c,budget,one,?_⟩
  dsimp only [Location.Start,Location.first,Location.go,probe]
  dsimp only [Stages.linearStart] at s
  exact s

end GI.LogSquared.Wide.Wire.Payload.Panel
end
