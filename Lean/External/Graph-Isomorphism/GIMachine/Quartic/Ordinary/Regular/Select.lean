module

public import GIMachine.Link
public import GIMachine.Bounded

@[expose] public section

/-!
# Bit dispatch for ordinary frames

A continuation has two header bits. The zero bank contains exit and
early comparison, and the one bank contains late comparison and the
elementary equation. Every arm starts with an unmodified payload. A
recursive ordinary call adds both the internal-call and ordinary tags.
-/

namespace GI.RAM.OrdinaryControl

def discard : Block := .basic (.op (.pop 0))

def choose (zero one : Block) : Block :=
  .branch (.top 0) (.seq discard one) (.seq discard zero)

def select (upper early late affine : Block) : Block :=
  choose (choose upper early) (choose late affine)

def descend : Block :=
  .seq (.basic (.op (.push 0 false))) (.seq (.basic (.op (.push 0 true))) .call)

def submit : Block := .seq (.basic (.op (.push 0 false))) .call

theorem discard_run (s : State) (b : Bool) (u : Bits) :
    RunsTo (.op (.pop 0)) (s.set 0 (b :: u)) (s.set 0 u) 1 := by
  have h := Executes.op (s.set 0 (b :: u)) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem tag_run (s : State) (b : Bool) (u : Bits) :
    RunsTo (.op (.push 0 b)) (s.set 0 u) (s.set 0 (b :: u)) 1 := by
  have h := Executes.op (s.set 0 u) (.push 0 b)
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

end GI.RAM.OrdinaryControl

