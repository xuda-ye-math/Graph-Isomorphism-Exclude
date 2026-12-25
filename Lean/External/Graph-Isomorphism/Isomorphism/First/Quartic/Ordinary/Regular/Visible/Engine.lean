module

public import Isomorphism.SingleExponential.Ordinary.Entry.Port
public import Isomorphism.First.Quartic.Ordinary.Regular.Gate
public import Isomorphism.First.Quartic.Ordinary.Residual.Visible
public import Isomorphism.First.Quartic.Ordinary.Exit.Goal

@[expose] public section

/-!
# Compiling the upper stopping test and final decode

The stopping test is run on the original presentation inside the
visible frame. On a recursive exit the original top-action prefix is
preserved byte for byte. On a terminal exit the stored frame and the
actual short answer are the only inputs to the decode program.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Gate

open GI.SingleExponential.Frames
open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM (topData visiblePacket)

structure Input where
  x : Sample
  F : Frame x.j
  size : ℕ

namespace Input

variable (i : Input)

def word := Codec.nat.put i.size ++ visiblePacket i.F

def marked :=
  if i.F.Reached i.x.hd then
    true :: ShortRead.Second.question i.size (i.F.question i.x.hd).pureTop
  else false :: i.word

end Input

abbrev Receipt := Σ i : Input,
  {r : (i.F.question i.x.hd).pureTop.Reply // (i.F.question i.x.hd).pureTop.Good r}

namespace Receipt

variable (i : Receipt)

def word := Replay.record ((i.1.F.question i.1.x.hd).pureTop.wireReply i.2.val) i.1.word

def output := i.1.x.j.encodeReply (i.1.F.process i.1.x.hd 0 i.2.val).1

end Receipt

variable {α : Type} {Γ : Context α} {i : α → Input}

theorem body (h : Word Γ (fun a => (i a).word)) :
    Word Γ (fun a => shortWord (i a).F) := by
  have hp := remove (m := fun a => (i a).size) (v := fun a => visiblePacket (i a).F) h
  exact (Fields.split (w := fun a => topData (i a).F)
    (tail := fun a => shortWord (i a).F) hp).2

theorem supplied (v : α → Bits)
    (h : Word (Port.context (fun a => (i a).x.d) v (fun _ => [])) (fun a => (i a).word)) :
    Given (Port.context (fun a => (i a).x.d) v (fun _ => [])) (fun a => (i a).x) .frame := by
  have hf := body h
  unfold shortWord FrameTable.Promotion.wrap at hf
  exact Given.ofWork (Port.degree _ _ _) (Fields.split (Fields.split hf).2).2
    (Port.work _ _ _)

variable (W : Traversal)

private theorem lastQuestion {x : α → Sample} (hx : Given Γ x .frame)
    (F : ∀ a, Frame (x a).j)
    (l : At Γ x (fun a => ((F a).route (x a).hd).last)) :
    Word Γ (fun a => ((F a).question (x a).hd).pureTop.encode) :=
  remove (m := fun a => (x a).j.measure)
    (v := fun a => ((F a).question (x a).hd).pureTop.encode) (Slices.question hx F l)

set_option maxHeartbeats 800000 in
include W in
theorem forward : Word (Port.context (fun i : Input => i.x.d) Input.word (fun _ => [])) Input.marked := by
  let Γ := Port.context (fun i : Input => i.x.d) Input.word (fun _ => [])
  have h := Port.source (fun i : Input => i.x.d) Input.word (fun _ => [])
  have hx := supplied (i := id) Input.word h
  have hg := Slices.ordinary_goal_all hx (F := Input.F) (body (i := id) h)
  have l := last W hx hg
  have top := lastQuestion (Γ := Γ) (x := Input.x) hx Input.F l
  have hm := measure (m := Input.size) (v := fun i => visiblePacket i.F) h
  have yes := (Word.bit Γ true).append (hm.put.append top)
  have no := (Word.bit Γ false).append h
  apply (Word.iteEq (reaches W hx hg) (Num.const _ 1) yes no).congr
  intro i
  by_cases e : i.F.Reached i.x.hd
  · rw [ite_eq_left (Image.bit_true e),Input.marked,ite_eq_left e]
    rfl
  rw [ite_eq_right (by rw [Image.bit_false e]; decide),Input.marked,ite_eq_right e]
  rfl

include W in
theorem backward : Word (Port.context (fun i : Receipt => i.1.x.d)
    Receipt.word (fun _ => [])) Receipt.output := by
  let x := fun i : Receipt => i.1.x
  let F := fun i : Receipt => i.1.F
  let q := fun i : Receipt => (F i).question (x i).hd
  have raw := Port.source (fun i : Receipt => i.1.x.d) Receipt.word (fun _ => [])
  have pair := Fields.split (w := fun i : Receipt => (q i).pureTop.wireReply i.2.val)
    (tail := fun i => i.1.word) (raw.drop (Num.const _ 1))
  have hx := supplied (i := fun i : Receipt => i.1) Receipt.word pair.2
  have hg := Slices.ordinary_goal_all hx (F := F) (body (i := fun i : Receipt => i.1) pair.2)
  exact finish W hx hg 0 (fun i => i.2.val) pair.1 (fun i => i.2.property)

def probe (k : ℕ) := Port.machine (fun i : Input => i.x.d) Input.word (fun _ => [])
  Input.marked k (forward W)

def decode (k : ℕ) := Port.machine (fun i : Receipt => i.1.x.d) Receipt.word (fun _ => [])
  Receipt.output k (backward W)

end GI.Quartic.Large.Linear.Engine.Gate

