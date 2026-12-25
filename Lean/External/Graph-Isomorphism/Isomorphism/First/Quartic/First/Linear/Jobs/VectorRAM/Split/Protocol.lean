module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Pair

@[expose] public section

/-!
# Collecting the projected replies and entering the synchronized table
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Quartic.Inflation

namespace Scene

variable (x : Scene)

abbrev kernel := x.attachment.relations.map (fun g => cover x.N g.val)
abbrev probeResponse := vectorReply x.probeFrame x.probeReply
abbrev tableLog := x.script.flatMap x.cellLog
abbrev first := Codec.nat.put (label x.attachment x.base)
abbrev rows := Codec.nat.list.list.list.put (projectors x.attachment)
abbrev images := Codec.nat.list.list.put (blockImages x.attachment)

theorem generators :
    (Solvable.generators x.probeReply).map (cover x.probeFrame) = x.kernel := by
  change _ = x.relations.generators.map (fun g => cover x.N g.val)
  rw [x.lifted,x.probeView,x.childView]
  unfold GI.Vector.Homogeneous.Relative.probeLift
  erw [List.map_map]
  rfl

end Scene

structure Ready {α : Type} (Γ : Formula.Context α) (x : α → Scene) : Prop where
  input : Input Γ x
  probe : Word Γ (fun i => (x i).probeQuery.word)
  base : Word Γ (fun i => (x i).first)
  cuts : Word Γ (fun i => (x i).rows)
  images : Word Γ (fun i => (x i).images)
  table : Plays Γ (fun i => (x i).tableLog) (fun i => (x i).array)

namespace Ready

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Ready Γ x)

include h

theorem start : Plays Γ (fun i => (x i).startLog) (fun i => (x i).probeResponse) :=
  (Plays.ask (vector_word h.probe) (fun i => (x i).probeResponse)).congr
    (fun i => (x i).start.symm) (fun _ => rfl)

theorem roots {f : β → α}
    (hw : Word (Γ.reindex f) (fun i => (x (f i)).probeResponse)) :
    PermList (Γ.reindex f) (fun i => (x (f i)).kernel) := by
  apply Word.congr (Solvable.parts (fun i => cover (x (f i)).probeFrame)
    (fun i => (x (f i)).probeReply) (h.input.data.degree.reindex f) hw).1
  intro i
  exact congrArg (Codec.permutation _).list.put (x (f i)).generators

theorem execute : Plays Γ (fun i => (x i).sample.log) (fun i => (x i).sample.answer) := by
  refine Plays.congr (l := fun i => (x i).startLog ++ ((x i).tableLog ++ (x i).lastLog))
    (v := fun i => (x i).word) ?_ (fun i => (x i).log.symm) (fun _ => rfl)
  apply Plays.bind h.start (r := fun i => (x i).tableLog ++ (x i).lastLog)
  intro β e probe
  have roots := h.roots (f := e) probe
  apply Plays.bind (h.table.reindex e) (r := fun i => (x (e i)).lastLog)
  intro γ f grid
  let g := e ∘ f
  have word : Word ((Γ.reindex e).reindex f) (fun i => attachmentWord (x (g i)).attachment) :=
    (((((h.input.data.word.reindex g).append (h.base.reindex g)).append
      (h.cuts.reindex g)).append (h.images.reindex g)).append grid).append (roots.reindex f)
  exact (Plays.ask (attach_word word) (fun i => (x (g i)).word)).congr
    (fun i => (x (g i)).stop.symm) (fun _ => rfl)

end Ready

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
