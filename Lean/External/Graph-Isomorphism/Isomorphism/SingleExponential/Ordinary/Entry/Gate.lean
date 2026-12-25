module

public import Isomorphism.SingleExponential.Ordinary.Entry.Port
public import Isomorphism.First.Quartic.Ordinary.Regular.Gate
public import GIReduce.Bound.SingleExponential.Ordinary.Dialogue

@[expose] public section

/-!
# The single-exponential kernel probe and the return from the top

The probe has two possible outputs. A leading true bit on its own
restores the saved transcript for the mixed program. A false bit
precedes the single top question. Its return is computed from the
original presentation and the actual short reply.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large
open GI.Quartic.Large.Linear.Engine
open GI.Quartic.Large.Linear.Engine.Adapter (FrameInput Return incoming)

def mark {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d) :=
  if F.Reached hd then false :: Linear.target F hd else [true]

theorem prepared {α : Type} (x : α → Sample) (F : ∀ i, Frame (x i).j) (y : α → Bits) :
    Given (Port.context (fun i => (x i).d) (fun i => shortWord (F i)) y) x .frame := by
  let d := fun i => (x i).d
  let v := fun i => shortWord (F i)
  have hw := Port.source d (fun i => shortWord (F i)) y
  unfold shortWord FrameTable.Promotion.wrap at hw
  exact Given.ofWork (Port.degree d v y) (Fields.split (Fields.split hw).2).2
    (Port.work d v y)

variable (W : Traversal)

abbrev source (a : FrameInput) := shortWord a.F
abbrev degree (a : FrameInput) := a.x.d
abbrev marked (a : FrameInput) := mark a.F a.x.hd

include W in
theorem mark_word : Word (Port.context degree source (fun _ => [])) marked := by
  let Γ := Port.context degree source (fun _ => [])
  have frame := Port.source degree source (fun _ => [])
  have hx := prepared FrameInput.x FrameInput.F (fun _ => [])
  have goal := Slices.goal hx FrameInput.he frame
  have last := Gate.last W hx goal
  have query := Slices.question hx FrameInput.F last
  have yes := (Word.bit Γ false).append ((Word.bit Γ true).append query)
  have no := Word.bit Γ true
  apply (Word.iteEq (Gate.reaches W hx goal) (Num.const Γ 1) yes no).congr
  intro a
  by_cases e : a.F.Reached a.x.hd
  · rw [ite_eq_left (Image.bit_true e),marked,mark,ite_eq_left e]
    rfl
  rw [ite_eq_right (by rw [Image.bit_false e]; decide),marked,mark,ite_eq_right e]

abbrev restored (a : Return) :=
  a.1.x.j.encodeReply (a.1.F.process a.1.x.hd 0 a.2.val).1

include W in
theorem restore_word : Word
    (Port.context (fun a : Return => degree a.1) (fun a => source a.1) incoming) restored := by
  let x := fun a : Return => a.1.x
  let F := fun a : Return => a.1.F
  let v := fun a : Return => source a.1
  let d := fun a : Return => degree a.1
  have hx := prepared x F incoming
  exact Primitive.positive W hx (F := F) (fun a => a.1.he) (Port.source d v incoming) 0
    (fun a => a.2.val) (Port.reply d v incoming) (fun a => a.2.property)

def probe (k : ℕ) := Port.machine degree source (fun _ => []) marked (k+1) (mark_word W)

def restore (k : ℕ) := Port.machine (fun a : Return => degree a.1)
  (fun a => source a.1) incoming restored k (restore_word W)

end GI.SingleExponential.Frames
