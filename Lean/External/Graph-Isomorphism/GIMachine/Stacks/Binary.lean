module

public import GIMachine.Stacks.Adapter

@[expose] public section

/-!
# A transfer rule for input-dependent binary subroutine specifications

The separate input and output stacks use zero and one-zero as the two
code words. This rule accepts a run even when the source also certifies
a workspace bound.
-/

noncomputable section

namespace GI.RAM.Stacks

namespace Binary

open Turing

def toIndex : Bool → Fin 2
  | false => 0
  | true => 1

def book : Book Bool :=
  ⟨2,⟨toIndex,fun i => decide (i.val = 1),by intro b; cases b <;> rfl,by
    show ∀ i : Fin 2, toIndex (decide (i.val = 1)) = i
    decide⟩⟩

abbrev word (x : List Bool) := book.pack x

theorem false_bit (x : List Bool) : word (false::x) = false :: word x := rfl
theorem true_bit (x : List Bool) : word (true::x) = true :: false :: word x := rfl
theorem width (x : List Bool) : (word x).length ≤ 2 * x.length := book.limit x

variable {α : Type} (U : TM2ComputableAux Bool Bool)
  (x y : α → List Bool) (t : α → ℕ) (sep : U.tm.k₀ ≠ U.tm.k₁)
  (runs : ∀ i, Nonempty (TM2OutputsInTime U.tm ((x i).map U.inputAlphabet.invFun)
    (some ((y i).map U.outputAlphabet.invFun)) (t i)))

include sep runs in
theorem transfer :
    ∃ (p : Program) (C : ℕ), ∀ i,
      RunsIn p (word (x i)) (word (y i))
        (C * (t i + 1 + (x i).length + (y i).length)) := by
  refine ⟨Adapter.program U book book,Adapter.cost U book book,fun i => ?_⟩
  obtain ⟨r⟩ := runs i
  exact Adapter.external_run U book book sep r

include sep runs in
theorem subroutine (P : Ports) :
    ∃ (p : Program) (C : ℕ), ∀ i s, P.ready s →
      RunsTo p (s.set P.input (word (x i))) (s.set P.output (word (y i))) (C * (t i+1)) := by
  refine ⟨Adapter.block U book book P,Adapter.overhead U book book P,fun i s h => ?_⟩
  obtain ⟨r⟩ := runs i
  exact Adapter.call U book book sep r P h

end Binary

end GI.RAM.Stacks
