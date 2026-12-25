module

public import GITheory.Auxiliary.Projection.Stage

@[expose] public section

/-!
# Convergence in twice the ambient dimension

The bound concerns strict rounds of the independent projection
tests. Each round uses the same original vector space.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {x y z : V} {p q : (RowEnd F V)ˣ} {a b : RowEnd F V}
  {U W : Submodule F V}
  {P Q : Set (RowEnd F V)}

namespace Stage

variable (S : Stage P Q x)

theorem fixed (h : S.Stable) : S.next = S := by
  have ext (a b : Stage P Q x) (hu : a.U = b.U) (hw : a.W = b.W) : a = b := by
    cases a
    cases b
    cases hu
    cases hw
    rfl
  exact ext _ _ h.1.symm h.2.symm

variable [Module.Finite F V]

theorem strict_rounds (k : ℕ) (h : ∀ i < k, ¬ (Stage.next^[i] S).Stable) :
    (Stage.next^[k] S).rank + k ≤ S.rank := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hl := ih (fun i hi => h i (by omega))
    have hd := (Stage.next^[k] S).decrease (h k (by omega))
    rw [Function.iterate_succ_apply']
    omega

theorem stop_after (k : ℕ) (hk : S.rank ≤ k) : (Stage.next^[k] S).Stable := by
  induction k generalizing S with
  | zero =>
    by_contra h
    have := S.decrease h
    omega
  | succ k ih =>
    by_cases h : S.Stable
    · rw [Function.iterate_fixed (S.fixed h)]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih S.next (Nat.le_of_succ_le_succ ((S.decrease h).trans_le hk))

theorem stable_after : (Stage.next^[2*finrank F V] S).Stable :=
  S.stop_after _ S.cap

theorem same_space :
    let T := Stage.next^[2*finrank F V] S
    T.U = T.W ∧ T.U = space T.D x ∧ T.U = space T.E x :=
  (Stage.next^[2*finrank F V] S).common S.stable_after

end Stage

end GI.Auxiliary.Projection
