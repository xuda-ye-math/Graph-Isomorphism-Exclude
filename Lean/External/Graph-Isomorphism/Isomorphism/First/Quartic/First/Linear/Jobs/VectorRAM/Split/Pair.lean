module

public import Isomorphism.First.Quartic.Ordinary.Layers.Options
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Order
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Executing one block transport

The two zero tests are local. For other pairs the child sees a vector
call on the stabilizer. Its coset is shifted by the alignment computed
on the parent before the resulting cell is inserted into the table.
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


namespace Scene

variable (x : Scene)

theorem childView (i : x.I) : cover (x.F i) = (cover x.N).comp (x.A.fix x.S i).subtype := by
  rfl

theorem probeView : cover x.probeFrame =
    (cover (x.F x.base)).comp x.baseChild.output.ker.subtype := by
  rfl

end Scene

variable {α : Type} {Γ : Formula.Context α} {x : α → Scene}

theorem vector_word {u : α → Bits} (h : Word Γ u) :
    Word Γ (fun i => vector (u i)) :=
  (Word.bit Γ true).append ((Word.bit Γ true).append ((Word.bit Γ false).append h))

theorem attach_word {u : α → Bits} (h : Word Γ u) :
    Word Γ (fun i => attach (u i)) :=
  (Word.bit Γ true).append ((Word.bit Γ true).append
    ((Word.bit Γ true).append ((Word.bit Γ true).append h)))

variable (i j : ∀ a, (x a).I) (h : Jobs.Transport.Data Γ (fun a => (x a).sibling (i a) (j a)))

include h

theorem unshifted :
    Plays Γ (fun a => (x a).cellLog (i a,j a))
      (fun a => vectorReply ((x a).F (i a)) ((x a).localReply (i a) (j a))) := by
  apply Plays.ifTest h.trivial
  · intro β e he
    apply (Plays.done (h.trivialReply.reindex e)).congr
    · exact fun a => ((x (e a)).empty_log _ _ (he a)).symm
    intro a
    rw [Scene.localReply,dite_eq_left (he a)]
    rfl
  intro β e he
  let v := fun a => vectorReply ((x (e a)).F (i (e a)))
    ((x (e a)).childReply (i (e a)) (j (e a)) (he a))
  apply (Plays.ask (vector_word (h.word.reindex e)) v).congr
  · exact fun a => ((x (e a)).one_log _ _ (he a)).symm
  intro a
  rw [Scene.localReply,dite_eq_right (he a)]

theorem shifted (ha : Scan.Table Γ (fun a =>
    cover (x a).N ((x a).A.align (x a).S (i a) (j a)))) :
    Plays Γ (fun a => (x a).cellLog (i a,j a))
      (fun a => vectorReply (x a).N ((x a).cells (i a) (j a)).data) := by
  apply (unshifted (x := x) i j h).finish
  intro β e recv
  let y := fun a => x (e a)
  let g := fun a => (y a).A.align (y a).S (i (e a)) (j (e a))
  let z := fun a => (y a).localReply (i (e a)) (j (e a))
  let f := fun a => ((y a).A.fix (y a).S (i (e a))).subtype
  have hw : Word (Γ.reindex e) (fun a => response ((cover (y a).N).comp (f a)) (z a)) := by
    apply recv.congr
    intro a
    dsimp only [vectorReply]
    erw [(y a).childView (i (e a))]
    rfl
  apply (GI.RAM.First.Quartic.Inflation.Solvable.shift (fun a => cover (y a).N) f g z
    (h.degree.reindex e) (ha.reindex e) hw).congr
  intro a
  erw [(y a).shift]
  rfl

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
