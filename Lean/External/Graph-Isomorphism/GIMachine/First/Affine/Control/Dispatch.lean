module

public import GIMachine.First.Affine.Control.Frame

@[expose] public section

/-!
# Four-way dispatch in a single finite table loop

A leading true bit keeps the loop active. The next two bits select
a lower step, an upper action, an intermediate step, or a return.
Each of the four selected blocks sees the untagged word.
-/

namespace GI.RAM.First.Affine.Control

open Sweep Listed

def tag (b c : Bool) (x : Bits) := true :: b :: c :: x

def lower := tag true true

def upper := tag true false

def middle := tag false true

def back := tag false false

def popZero := Program.op (.pop 0)

def split (p q : Block) := Block.branch (.top 0)
  (.seq (.basic popZero) p) (.seq (.basic popZero) q)

def pushBack := Program.seq (.op (.push 0 false))
  (.seq (.op (.push 0 false)) (.op (.push 0 true)))

def complete (deg : ℕ) := Program.branch (.empty (stack deg))
  (.op (.push 0 false)) (Listed.pop (deg+12))

structure Code where
  low : Block
  high : Block
  next : Block

def route (deg : ℕ) (c : Code) (a b : Bool) :=
  if a then if b then c.low else c.high.seq (.basic pushBack)
  else if b then c.next else .basic (complete deg)

def body (deg : ℕ) (c : Code) := Block.seq (.basic popZero)
  (split (split c.low (c.high.seq (.basic pushBack))) (split c.next (.basic (complete deg))))

def program (deg : ℕ) (c : Code) := Block.seq (.loop (.top 0) (body deg c)) (.basic popZero)

variable {Q : Type} {P : Q → State → State → Prop}
    {s t : State} {l : List Q} {n : ℕ} {p q : Block}

theorem popZero_run (s : State) (b : Bool) (w : Bits) :
    RunsTo popZero (s.set 0 (b :: w)) (s.set 0 w) 1 := by
  have h := Executes.op (s.set 0 (b :: w)) (.pop 0)
  rw [Op.apply,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem pushBack_run (s : State) (w : Bits) :
    RunsTo pushBack (s.set 0 w) (s.set 0 (back w)) 5 := by
  have h := (Executes.op (s.set 0 w) (.push 0 false)).seq
    ((Executes.op _ (.push 0 false)).seq (Executes.op _ (.push 0 true)))
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

theorem split_run (b : Bool) (w : Bits)
    (h : LocalRun P (if b then p else q) (s.set 0 w) t l n) :
    LocalRun P (split p q) (s.set 0 (b :: w)) t l (3+n) := by
  obtain ⟨m,hm,he⟩ := LocalRun.after (popZero_run s b w) h
  refine ⟨1+m,.branch ?_,by omega⟩
  cases b <;> exact hm

abbrev Moves (deg : ℕ) (c : Code) (P : Q → State → State → Prop) :=
  Segment P (.top 0) (body deg c)

variable {deg : ℕ} {c : Code}

theorem dispatch (a b : Bool) (w : Bits)
    (h : LocalRun P (route deg c a b) (s.set 0 w) t l n) :
    Moves deg c P (s.set 0 (tag a b w)) t l (9+n) := by
  have hr : LocalRun P
      (if a then split c.low (c.high.seq (.basic pushBack)) else split c.next (.basic (complete deg)))
      (s.set 0 (b :: w)) t l (3+n) := by
    cases a <;> exact split_run b w h
  have hs := split_run a (b :: w) hr
  have hi := LocalRun.after (popZero_run s true (a :: b :: w)) hs
  intro _ _ _ hr
  exact Segment.mono (m := 9+n) (Segment.step (v := .top 0) rfl hi) (by omega) hr

theorem lower_run (w : Bits) (h : LocalRun P c.low (s.set 0 w) t l n) :
    Moves deg c P (s.set 0 (lower w)) t l (9+n) :=
  dispatch true true w h

theorem middle_run (w : Bits) (h : LocalRun P c.next (s.set 0 w) t l n) :
    Moves deg c P (s.set 0 (middle w)) t l (9+n) :=
  dispatch false true w h

theorem upper_run (w z : Bits) (h : LocalRun P c.high (s.set 0 w) (t.set 0 z) l n) :
    Moves deg c P (s.set 0 (upper w)) (t.set 0 (back z)) l (15+n) :=
  Segment.mono (dispatch (deg := deg) (c := c) true false w (h.before (pushBack_run t z))) (by omega)

end GI.RAM.First.Affine.Control
