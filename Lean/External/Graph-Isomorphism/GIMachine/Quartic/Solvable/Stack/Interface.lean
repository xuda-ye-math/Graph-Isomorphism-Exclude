module

public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Two successive calls per nonterminal job

A parent first requests a child. Its reply determines the input of
the second child, whose reply is already the parent's answer. The
rank bounds the entire computation, including the two transitions
between the jobs. The room bounds a single input or reply.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Stack

open Formula

structure Spec (J : Type 1) where
  input : J → Bits
  output : J → Bits
  call : J → Option (J × J)
  rank : J → ℕ
  room : J → ℕ
  positive : ∀ x, 1 ≤ rank x
  smallIn : ∀ x, (input x).length ≤ room x
  smallOut : ∀ x, (output x).length ≤ room x
  decrease : ∀ x y z, call x = some (y,z) → rank y + rank z + 2 ≤ rank x
  space : ∀ x y z, call x = some (y,z) → room y ≤ room x ∧ room z ≤ room x
  answer : ∀ x y z, call x = some (y,z) → output z = output x

variable {J : Type 1}

def Spec.command (D : Spec J) (x : J) : Bits :=
  match D.call x with
  | none => false :: D.output x
  | some (y,_) => true :: D.input y

structure Runs (D : Spec J) : Prop where
  down : ∀ {α : Type} {Γ : Context α} (x : α → J),
    Word Γ (fun a => D.input (x a)) → Word Γ (fun a => D.command (x a))
  up : ∀ {α : Type} {Γ : Context α} (x y z : α → J),
    (∀ a, D.call (x a) = some (y a,z a)) →
    Word Γ (fun a => D.input (x a)) → Word Γ (fun a => D.output (y a)) →
    Word Γ (fun a => D.input (z a))

end GI.RAM.First.Quartic.Inflation.Solvable.Stack

