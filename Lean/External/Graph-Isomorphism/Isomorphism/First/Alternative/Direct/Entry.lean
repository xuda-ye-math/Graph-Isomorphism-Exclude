module

public import Isomorphism.First.Alternative.Direct.Guard
public import Isomorphism.First.Driver.Program
public import GIMachine.Window.Direct

@[expose] public section

/-!
# A direct entry for the recursive stack

Registers 26 through 28 retain the degree parameter, mode and stack.
The next k registers and all memory are available to the caller.
The window routine uses its disjoint work registers and returns the
exact compressed packet in slot zero for every small degree.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Direct

open GI.RAM GI.RAM.Driver GI.Faithful.Window

def registers : Registers where
  slot := 0
  stack := 28
  mode := 27
  stack_slot := by decide
  mode_slot := by decide
  mode_stack := by decide

def inner (k : ℕ) : Interface where
  slot := 0
  degree := 26
  different := by decide
  ready s := s.reg 27 = [] ∧
    ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26 + (3+k) ≤ i → s.reg i = []

def finish (k : ℕ) : Program :=
  .seq (RAM.Window.directProgram (3+k)) (.op (.push 27 false))

def dispatch (k : ℕ) (B : Code) : Code where
  enter := WindowGuard.select (finish k) B.enter
  resume := B.resume

variable {k d : ℕ} (x : Faithful.Input d) (s : State) (hs : (inner k).prepared d s)
    (tail : Bits)

include hs

theorem scratch (i : ℕ) (hi : (1 ≤ i ∧ i ≤ 25) ∨ 26 + (3+k) ≤ i) :
    (registers.state s x.payload.encode tail).reg i = [] := by
  change ((s.set 0 x.payload.encode).set 28 tail).reg i = []
  rw [State.set_other _ (show i ≠ 28 by omega), State.set_other _ (show i ≠ 0 by omega)]
  exact hs.1.2 i hi

theorem enter (B : Code) {t : State} {m : ℕ}
    (run : RunsTo (if x.degree + 2 ≤ (Scales.mk d).P then finish k else B.enter)
      (registers.state s x.payload.encode tail) t m) :
    RunsTo (dispatch k B).enter (registers.state s x.payload.encode tail) t
      (200*(x.degree+2+d)^2 + m) :=
  WindowGuard.select_run x.degree d ((Faithful.Payload.bodyCodec x.degree).put x.payload.data)
    (by simp [Registers.state, registers, Faithful.Payload.encode]; rfl) hs.2
    (fun i h₁ h₂ => scratch x s hs tail i (.inl ⟨h₁,h₂⟩)) run

theorem finish_run (e : ℕ) :
    let r := Faithful.Window.apply Bridge.algorithm e x
    RunsTo (finish k) (registers.state s x.payload.encode tail)
      (registers.returned s (x.encodeReply r.1) tail)
      (1 + RAM.Window.directFactor (3+k) * r.2^120 + 1) := by
  have hr := RAM.Window.direct_run (3+k) e x (registers.state s x.payload.encode tail)
    (by simp [Registers.state, registers]) (scratch x s hs tail)
  have he := hr.seq (Executes.op _ (.push 27 false)).within
  have hm : s.reg 27 = [] := hs.1.1
  simp (disch := decide) only [Registers.state, registers, Op.apply, Op.cost,
    State.swap_set _ (show 28 ≠ 0 by decide), State.set_set, State.set_other, hm] at he
  exact he

end GI.Graph.FirstPlans.Alternative.Direct
