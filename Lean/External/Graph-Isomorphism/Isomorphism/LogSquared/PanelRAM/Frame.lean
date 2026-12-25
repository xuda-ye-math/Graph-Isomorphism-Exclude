module

public import Isomorphism.LogSquared.PayloadRAM.Return
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Exact
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ports

@[expose] public section

/-! # Ordinary reads for a chart and its paired center chart -/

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

namespace Frame
variable (x : Callback.FrameJob)

abbrev stage : StageInput :=
  ⟨x.d,x.hd,x.j,x.F,x.cut.frame_exact x.B x.gen x.gamma x.z x.L x.geometry,x.measure⟩

def Answers (l : Script) (z : GI.Tables.Answer x.H) : Prop :=
  ∃ b : x.j.Reply, Exit.Matches (stage x) b l ∧ z = x.recover b

end Frame

variable (x : Setting) (hd : 5 ≤ x.d) (hm : x.L.Masked)

def Ordinary (z : Test x.H) (l : Script) (b : GI.Tables.Answer x.H) : Prop :=
  ∃ r, Frame.Answers (x.job hd hm z) l r ∧ b = x.C.packed r

def Center (hs : x.C.selected = true) (p : GeneratorCoset (x.H × x.H))
    (l : Script) (b : GI.Tables.Answer (x.H × x.H)) : Prop :=
  let t := Twin.mk x hs
  ∃ r, Frame.Answers (t.job hd hm p) l r ∧ b = r.map (GeneratorCoset.project t.read)

end GI.LogSquared.Wide.Wire.Payload.Panel
end
