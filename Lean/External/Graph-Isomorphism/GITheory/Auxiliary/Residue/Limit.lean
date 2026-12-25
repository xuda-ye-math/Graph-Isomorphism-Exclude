module

public import GITheory.Auxiliary.Residue.Extension

@[expose] public section

/-!
# A one-sided stopping bound

A paired word space surviving the test embeds into the first algebra.
If the space is still incomplete, each multiplication step increased
the dimension, starting at dimension at least one. The zero algebra
is already complete at the initial test.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]
variable {G : Type*} [Group G]

namespace Words

variable [FiniteDimensional F A] {U : Submodule F A}

theorem strict (one : (1 : A) ∈ U) (j : ℕ)
    (h : layer U j ≠ (Algebra.adjoin F (U : Set A)).toSubmodule) :
    j < finrank F (layer U j) := by
  induction j with
  | zero =>
    refine Nat.pos_of_ne_zero fun hz => ?_
    have ho : (1 : A) ∈ (⊥ : Submodule F A) := (Submodule.finrank_eq_zero.mp hz).le one
    have := subsingleton_of_zero_eq_one (show (1 : A) = 0 from ho).symm
    exact h (full one fun x _ => (Subsingleton.elim 1 x) ▸ identity one 0)
  | succ j ih =>
    have hl : layer U j < layer U (j+1) := by
      refine ⟨grow one j,fun he => h (le_antisymm (subset U _) ?_)⟩
      exact (full one he).ge.trans (grow one j)
    exact lt_of_le_of_lt (ih (fun he =>
      h (le_antisymm (subset U _) (he.ge.trans hl.le)))) (Submodule.finrank_lt_finrank_of_lt hl)

end Words

namespace Rule

variable (P : Rule F G D A B)

variable {P} {S : Slice F G A B} {n : ℕ} [FiniteDimensional F A] [FiniteDimensional F B]
    (h : P.Accurate S n) (hu : P.Unital) (hn : finrank F A ≤ n)

include h hu hn

theorem final_graph (g : G) : (S.graph g).range = (P.combined g).toSubmodule := by
  have hm : finrank F (Words.layer (P.pair g).range n) ≤ n := by
    rw [← h g]
    exact (S.graph g).finrank_range_le.trans (S.U.finrank_le.trans hn)
  rw [h g]
  exact by_contra fun he => (Nat.not_lt_of_ge hm) (Words.strict (P.one hu g) n he)

theorem final_iff (g : G) : ∃! f, P.Extends g f :=
  extension_iff.mp fun z hz => S.valid g z ((final_graph h hu hn g).ge hz)

end Rule

end GI.Auxiliary.Residue
