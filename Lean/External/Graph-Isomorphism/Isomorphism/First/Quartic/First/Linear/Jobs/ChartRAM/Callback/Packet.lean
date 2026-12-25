module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Presentation

@[expose] public section

/-!
# The visible upper packet and its return filter

The top must be reevaluated on the compressed generators. The frame
key and the pointwise lift property determine every installed row.
No chart-side top, root or relation is inferred from a reply.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

open GI.Tasks GI.Faithful.Ordinary.Frame

open GI.Abelian.Preliminary GI.RAM.ShortRead.Pullback

namespace Callback


namespace FrameJob

def Answers (x : FrameJob) (l : Script) (z : Option (GeneratorCoset x.H)) : Prop :=
  ∃ a : x.j.Reply, Describes x.input l (x.j.encodeReply a) ∧ z = x.recover a

end FrameJob

variable {α β : Type} {Γ : Context α} {x : α → FrameJob}

namespace Presentation

variable (h : Presentation Γ x)
include h

theorem topData : TopData Γ (fun i => (x i).F) := by
  have hB := h.reduce (fun i => (x i).B) h.cover
  exact ⟨h.topDegree,Atom.Lift.transfer (fun i => (x i).H.subtype) (fun i => (x i).top)
    (fun i => (x i).H.subtype_injective) (fun i => (x i).B)
    (fun i => (x i).C.view.reduce (x i).B) (fun i => (x i).gen) h.size h.topDegree
    h.cover h.top hB⟩

theorem frame : Word Γ (fun i => packet (x i).F) :=
  Regular.Layers.Visible.writePacket (F := fun i => (x i).F)
    h.size h.key (fun i => (x i).pointwise)
    (h.reduce (fun i => (x i).C.roots) h.roots)
    (h.reduce (fun i => (x i).B) h.cover) (h.reduce (fun i => (x i).N) h.relations)
    (h.reducedCoset (fun i => (x i).z.right) h.right)
    (h.reducedCoset (fun i => (x i).z.left) h.left)

theorem known : Known Γ (fun i => (x i).input) :=
  ⟨h.degree,h.work,h.measure.put.append (ChildTop.write h.topData h.frame)⟩

theorem returnWord (a : ∀ i, (x i).j.Reply)
    (ha : Word Γ (fun i => (x i).j.encodeReply (a i))) :
    Word Γ (fun i => reply (x i).H.subtype ((x i).recover (a i))) :=
  Replies.filter (fun i => (x i).H.subtype) (fun i => (x i).H.subtype_injective) h.size
    (fun i => (x i).N) (fun i => (x i).z.left) h.relations h.left a ha

theorem run (W : Traversal) (l : α → Script) (z : ∀ i, Option (GeneratorCoset (x i).H))
    (ans : ∀ i, (x i).Answers (l i) (z i)) :
    Plays Γ l (fun i => reply (x i).H.subtype (z i)) := by
  choose a desc he using ans
  have hw := h.known.run W desc
  apply Plays.finish hw
  intro β e recv
  apply ((h.reindex e).returnWord (fun i => a (e i)) recv).congr
  intro i
  exact congrArg (reply (x (e i)).H.subtype) (he (e i)).symm

end Presentation
end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


