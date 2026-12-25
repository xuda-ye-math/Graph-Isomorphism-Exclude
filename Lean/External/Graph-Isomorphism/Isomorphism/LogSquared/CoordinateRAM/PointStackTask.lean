module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackFrame

@[expose] public section

/-! # A subspace comparison retains its original action and ordered spanning lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead

structure Task where
  K : Type
  V : Type
  S : Type
  [field : Field K]
  [dec : DecidableEq K]
  [add : AddCommGroup V]
  [moduleV : Module K V]
  [group : Group S]
  n : ℕ
  a : Basis (Fin n) K V
  ρ : ProjectiveRight K S V
  cyclic : Stack.Cyclic ρ n
  U : Submodule K V
  W : Submodule K V
  xs : List V
  ys : List V
  source : rowSpan K xs = U
  target : rowSpan K ys = W
  degree : ℕ
  act : S →* Perm degree

attribute [instance] Task.field Task.dec Task.add Task.moduleV Task.group

namespace Task
variable (t : Task)

abbrev left := explicitBasis t.a t.U t.xs t.source
abbrev right := explicitBasis t.a t.W t.ys t.target
abbrev same := t.left.1 = t.right.1

abbrev answer := (Stack.withBases t.ρ t.a t.cyclic t.U t.W t.left t.right).answer
def word := Solvable.reply t.act t.answer

abbrev first := Stack.frame t.left.2
abbrev second (e : t.same) := Stack.frame (align t.left t.right e)
abbrev call (e : t.same) := t.cyclic t.left.1 (Stack.rank_le t.left.2 t.a)
  t.first (t.second e) (Stack.frame_injective _) (Stack.frame_injective _)

theorem reject (e : ¬t.same) : t.word = [false] := by
  unfold word answer
  rw [mismatch _ _ _ _ _ e]
  rfl

theorem compare (e : t.same) : t.word = Solvable.reply t.act (t.call e).answer :=
  congrArg (Solvable.reply t.act) (equal_rank _ _ _ _ _ e)

end Task

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
