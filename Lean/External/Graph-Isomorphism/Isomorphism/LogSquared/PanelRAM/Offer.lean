module

public import Isomorphism.LogSquared.PanelRAM.Frame
public import Isomorphism.LogSquared.PayloadRAM.Return

@[expose] public section

/-! # Write the child frame and filter its answer in the current clock -/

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

open GI.Quartic.OrdinaryRAM
open GI.Quartic.Large.Linear.Engine
open Jobs.ChartRAM.Callback
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]


namespace Frame
variable {x : α → FrameJob} (h : Presentation Γ x)
include h

theorem topData : TopData Γ (fun i => (x i).F) := by
  have hB := h.reduce (fun i => (x i).B) h.cover
  exact ⟨h.topDegree,Atom.Lift.transfer (fun i => (x i).H.subtype) (fun i => (x i).top)
    (fun i => (x i).H.subtype_injective) (fun i => (x i).B)
    (fun i => (x i).C.view.reduce (x i).B) (fun i => (x i).gen) h.size h.topDegree
    h.cover h.top hB⟩

theorem frame : Word Γ (fun i => packet (x i).F) :=
  GI.Quartic.OrdinaryRAM.Regular.Layers.Visible.writePacket (F := fun i => (x i).F)
    h.size h.key (fun i => (x i).pointwise)
    (h.reduce (fun i => (x i).C.roots) h.roots)
    (h.reduce (fun i => (x i).B) h.cover) (h.reduce (fun i => (x i).N) h.relations)
    (h.reducedCoset (fun i => (x i).z.right) h.right)
    (h.reducedCoset (fun i => (x i).z.left) h.left)

theorem returnWord (a : ∀ i, (x i).j.Reply)
    (ha : Word Γ (fun i => (x i).j.encodeReply (a i))) :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (x i).H.subtype ((x i).recover (a i))) :=
  Replies.filter (fun i => (x i).H.subtype) (fun i => (x i).H.subtype_injective) h.size
    (fun i => (x i).N) (fun i => (x i).z.left) h.relations h.left a ha

theorem visible : Word Γ (fun i => visiblePacket (x i).F) :=
  ChildTop.write (topData h) (frame h)

end Frame

end GI.LogSquared.Wide.Wire.Payload.Panel
end
