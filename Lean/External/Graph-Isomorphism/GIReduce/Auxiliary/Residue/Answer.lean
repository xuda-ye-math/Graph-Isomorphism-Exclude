module

public import GIReduce.Auxiliary.Residue.Solve

@[expose] public section

/-!
# The two exits of a simultaneous test

All solutions survive. A universal certificate is equivalent to
existence at every input. The first failed comparison returns an
actual empty answer or a short proper coset on the original group.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]

namespace Test

variable {T : G → Prop} {s : ℕ} (r : Test T s)

def set : Set G := match r with
  | .full _ => Set.univ
  | .proper z => answers z.answer

def calls := match r with
  | .full _ => 0
  | .proper z => z.requests

theorem all : r.set = Set.univ ↔ ∀ g, T g := by
  cases r with
  | full h => exact iff_of_true rfl h
  | proper z =>
    refine iff_of_false z.proper fun h => z.proper ?_
    exact Set.eq_univ_of_forall fun g => z.covers g (h g)

theorem subset : {g | T g} ⊆ r.set := by
  cases r with
  | full _ => exact Set.subset_univ _
  | proper z => exact fun _ hg => z.covers _ hg

theorem short (h : r.set ≠ Set.univ) : r.set = ∅ ∨
    ∃ z : GeneratorCoset G, r.set = RightSet (listGroup z.generators) z.rep ∧
      z.generators.length ≤ s*s := by
  cases r with
  | full _ => exact (h rfl).elim
  | proper z =>
    change answers z.answer = ∅ ∨ _
    cases he : z.answer with
    | none => exact Or.inl rfl
    | some w =>
      exact Or.inr ⟨w,show answers z.answer = _ by rw [he]; rfl,z.small _ he⟩

theorem price : r.calls ≤ allowance s := by
  cases r with
  | full _ => exact Nat.zero_le _
  | proper z => exact z.bound

end Test

end GI.Auxiliary.Residue
