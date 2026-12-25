module

public import GIMachine.Quartic.Solvable.Stack.Interface

@[expose] public section

/-!
# Certified traces of solvable comparisons

A rule names the wire input and output of a computation. When it
calls a child, the link records that child's input and response
and the input of the continuation. Only the trace proof sees the
response before the child has run.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Derivation

open Formula

structure Link where
  first : Bits
  response : Bits
  resume : Bits

structure Rule where
  input : Bits
  output : Bits
  call : Option Link

def Rule.command (x : Rule) : Bits :=
  match x.call with
  | none => false :: x.output
  | some l => true :: l.first

structure Runs (R : Rule → Prop) : Prop where
  down : ∀ {α : Type} {Γ : Context α} (x : α → Rule), (∀ a, R (x a)) →
    Word Γ (fun a => (x a).input) → Word Γ (fun a => (x a).command)
  up : ∀ {α : Type} {Γ : Context α} (x : α → Rule) (l : α → Link),
    (∀ a, R (x a)) → (∀ a, (x a).call = some (l a)) →
    Word Γ (fun a => (x a).input) → Word Γ (fun a => (l a).response) →
    Word Γ (fun a => (l a).resume)

inductive Trace (R : Rule → Prop) (room : ℕ) : ℕ → Bits → Bits → Prop
  | leaf {x : Rule} {n : ℕ} :
    R x → x.input.length ≤ room → x.output.length ≤ room → x.call = none →
    1 ≤ n → Trace R room n x.input x.output
  | branch {x : Rule} {l : Link} {n i j : ℕ} :
    R x → x.input.length ≤ room → x.output.length ≤ room → x.call = some l →
    Trace R room i l.first l.response → Trace R room j l.resume x.output →
    i+j+2 ≤ n → Trace R room n x.input x.output

end GI.RAM.First.Quartic.Inflation.Solvable.Derivation
