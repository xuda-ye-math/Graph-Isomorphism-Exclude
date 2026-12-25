module

public import Isomorphism.LogSquared.SyncRAM.Roster
public import Isomorphism.LogSquared.SyncRAM.Certificate
public import Isomorphism.LogSquared.PayloadRAM.Pieces

@[expose] public section

/-! # Restore the attachment reply after exactly the observed suffix -/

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

variable {h : Host e} {main : GI.CFSG}
namespace Visit
variable (v : Visit h main)

variable (b : Budget h)
abbrev result (a : v.a.Projected) := (v.follow b a).body.run h.f
abbrev records (a : v.a.Projected) (l : Script) :=
  Local.Capture h.W h.P h.f v.node (v.follow b a).body ((v.follow b a).visits h.f) l
abbrev response (r : v.a.parent.frame.Raw) := Jobs.vectorReply v.a.parent.frame r

def Accepted (l : Script) (r : v.a.parent.frame.Raw) : v.a.Projected → Prop
  | none => l = [] ∧ r = none
  | some c => ∃ z, (v.scene c).Certificate main b l z ∧ r = v.q.reply v.gate c z

theorem suffix (a : v.a.Projected) :
    ∃ l, v.records b a l ∧ v.Accepted b l (v.result b a) a := by
  cases a with
  | none => exact ⟨[],Local.Record.nil,rfl,rfl⟩
  | some c =>
    obtain ⟨l,z,⟨trace,out⟩,cert⟩ := (v.scene c).recorded main b
    exact ⟨l,trace,z,cert,out⟩

end Visit

def rule (main : GI.CFSG) (h : Host e) : Stack.Rule := fun w l r =>
  ∃ (v : Visit h main) (b : Budget h) (s : Script) (ans : v.a.parent.frame.Raw),
    v.Accepted b s ans v.projected ∧ w = v.request ∧ l = v.frontLog ++ s ∧ r = v.response ans

end GI.LogSquared.Wide.Wire.Payload.Joint
end
