module

public import GIMachine.Quartic.Solvable.Derivation.Job
public import GIMachine.Quartic.Solvable.Stack.Result

@[expose] public section

/-!
# Compiling a trace by the solvable stack machine

Each job is one certified trace. Its two child jobs have the
remaining ranks and the same packet allowance. On returning from
a child, the local resume formula receives its actual output.
The witness of a trace is never an input to the wire program.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Derivation

open Formula

noncomputable def spec (R : Rule → Prop) : Stack.Spec (Job R) where
  input := Job.input
  output := Job.output
  call x := x.view.call
  rank := Job.rank
  room := Job.room
  positive x := x.trace.positive
  smallIn x := x.trace.smallIn
  smallOut x := x.trace.smallOut
  decrease x y z e := (x.view.branch y z e).1
  space x y z e :=
    let h := (x.view.branch y z e).2
    ⟨h.1,h.2.1⟩
  answer x y z e := (x.view.branch y z e).2.2.2

variable {R : Rule → Prop}

theorem Job.command (x : Job R) : x.rule.command = (spec R).command x := by
  simp only [Job.rule,Rule.command,Stack.Spec.command,spec]
  cases x.view.call <;> rfl

theorem Runs.stack (run : Runs R) : Stack.Runs (spec R) where
  down x h := (run.down (fun a => (x a).rule) (fun a => (x a).valid) h).congr
    (fun a => (x a).command)
  up x y z e hx hy := run.up (fun a => (x a).rule) (fun a => Job.link (y a,z a))
    (fun a => (x a).valid) (fun a => congrArg (Option.map Job.link) (e a)) hx hy

variable {α : Type} {Γ : Context α} {room n : α → ℕ} {input output : α → Bits}

theorem Trace.compute (run : Runs R) (hr : Num Γ room) (hn : Num Γ n)
    (hi : Word Γ input) (ht : ∀ a, Trace R (room a) (n a) (input a) (output a)) :
    Word Γ output :=
  run.stack.compute (fun a => ⟨room a,n a,input a,output a,ht a⟩) hi hn hr

theorem Trace.compute_le (run : Runs R) {r m : α → ℕ} (hr : Num Γ r) (hm : Num Γ m)
    (hi : Word Γ input) (ht : ∀ a, Trace R (room a) (n a) (input a) (output a))
    (space : ∀ a, room a ≤ r a) (time : ∀ a, n a ≤ m a) : Word Γ output :=
  run.stack.compute_le (fun a => ⟨room a,n a,input a,output a,ht a⟩) hi hm hr time space

end GI.RAM.First.Quartic.Inflation.Solvable.Derivation
