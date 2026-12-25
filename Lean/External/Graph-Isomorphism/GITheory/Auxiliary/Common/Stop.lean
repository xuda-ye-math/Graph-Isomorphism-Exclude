module

public import GITheory.Auxiliary.Common.Descent

@[expose] public section

/-!
# Convergence of the history update

The next algebra depends only on the source data. No equality test
on subalgebras is needed. After a number of rounds bounded by the
dimension of the initial history both spans equal the common history.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} (s : R.Supports A) (w : R.flip.Supports B)
    [Finite M] (C : Subalgebra F M)

def Balanced := s.span C = C ∧ w.span C.op = C.op

theorem balanced_iff : Balanced s w C ↔ meetSpans s w C = C := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [meetSpans,other,h₁,h₂,Subalgebra.unop_op,inf_idem]
  · intro h
    have hl : C ≤ s.span C := h.ge.trans inf_le_left
    have hr : C ≤ other w C := h.ge.trans inf_le_right
    refine ⟨le_antisymm (s.span_le C) hl,le_antisymm (w.span_le _) ?_⟩
    intro z hz
    exact hr hz

variable [Module.Finite F M]

theorem drop (h : ¬ Balanced s w C) :
    finrank F (meetSpans s w C) < finrank F C := by
  have hl := lt_of_le_of_ne (meet_le s w C) ((balanced_iff _ _ _).not.mp h)
  rw [← Subalgebra.finrank_toSubmodule, ← Subalgebra.finrank_toSubmodule C]
  exact Submodule.finrank_lt_finrank_of_lt
    (show (meetSpans s w C).toSubmodule < C.toSubmodule from
      lt_of_le_not_ge hl.le (fun e => hl.not_ge e))

theorem after (k : ℕ) (hk : finrank F C ≤ k) : Balanced s w ((meetSpans s w)^[k] C) := by
  induction k generalizing C with
  | zero =>
    by_contra h
    have := drop s w C h
    omega
  | succ k ih =>
    by_cases h : Balanced s w C
    · rw [Function.iterate_fixed ((balanced_iff s w C).mp h)]
      exact h
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.le_of_succ_le_succ ((drop s w C h).trans_le hk))

theorem cap : Balanced s w ((meetSpans s w)^[finrank F M] C) :=
  after s w C _ (Submodule.finrank_le C.toSubmodule)

end Regular

end GI.Auxiliary.Common
