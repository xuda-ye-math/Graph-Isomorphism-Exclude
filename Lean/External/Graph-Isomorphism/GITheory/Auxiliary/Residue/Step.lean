module

public import GITheory.Auxiliary.Residue.Compression

@[expose] public section

/-!
# Advancing all paired word spaces with one kernel test

The target evaluation of a tensor uses the previous final injection.
The group action belongs entirely to the source tensor.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]
variable {G : Type*} [Group G]

namespace Rule

variable (P : Rule F G D A B)

def Accurate (S : Slice F G A B) (j : ℕ) : Prop :=
  ∀ g, (S.graph g).range = Words.layer (P.pair g).range j

theorem first (h : ∀ g, P.aligned g) (s : P.Section) :
    P.Accurate (compress h s) 0 := compressed h s

variable (S : Slice F G A B)

def extend : Rule F G (S.U ⊗[F] D) A B where
  action := diagonal S.action P.action
  left := times S.U.subtype P.left
  right := times S.last P.right

theorem extend_eval (g : G) :
    (P.extend S).pair g = times (S.graph g) (P.pair g) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (P.extend S).pair g (x ⊗ₜ[F] y) = times (S.graph g) (P.pair g) (x ⊗ₜ[F] y)
  rw [pair_eval,extend,times_pure,times_pure,diagonal_pure,times_pure]
  rfl

variable {P S} {j : ℕ} (e : P.Accurate S j)

include e in
theorem advance (g : G) :
    ((P.extend S).pair g).range = Words.layer (P.pair g).range (j+1) := by
  rw [extend_eval,times_range,e g,Words.layer]

include e in
theorem step (h : ∀ g, (P.extend S).aligned g) (s : (P.extend S).Section) :
    P.Accurate (compress h s) (j+1) := fun g =>
  (compressed h s g).trans (advance e g)

theorem necessary (g : G) (hg : P.coherent g) : P.aligned g :=
  (P.aligned_iff g).mpr fun z hz => hg z (Algebra.subset_adjoin hz)

include e in
theorem needed (g : G) (hg : P.coherent g) : (P.extend S).aligned g := by
  rw [aligned_iff,good,advance e]
  exact fun z hz => hg z (Words.subset _ _ hz)

include e in
theorem last [FiniteDimensional F A] [FiniteDimensional F B]
    (hu : P.Unital) (hj : finrank F A + finrank F B ≤ j) (g : G) :
    (S.graph g).range = (P.combined g).toSubmodule := by
  rw [e]
  exact Words.done (P.one hu g) ((finrank_prod).le.trans hj)

include e in
theorem complete [FiniteDimensional F A] [FiniteDimensional F B]
    (hu : P.Unital) (hj : finrank F A + finrank F B ≤ j) (g : G) : P.coherent g := by
  intro z hz
  exact S.valid g z ((last e hu hj g).ge hz)

end Rule

end GI.Auxiliary.Residue
