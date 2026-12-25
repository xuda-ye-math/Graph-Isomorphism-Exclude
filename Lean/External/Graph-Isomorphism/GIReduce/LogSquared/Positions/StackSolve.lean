module

public import GIReduce.LogSquared.Positions.StackFrame

@[expose] public section

/-!
# Reducing subspace transport to a single cyclic comparison using computed rows
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V R : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

variable {n : ℕ} (ρ : ProjectiveRight F S V) (a : Basis (Fin n) F V)

structure Reply (L : Set S) where
  answer : Option (GeneratorCoset S)
  sound : answers answer = L
  short : BudgetTest.Short answer

abbrev Rows (F V : Type) [Field F] [AddCommGroup V] [Module F V] (k : ℕ) :=
  (Fin k → F) →ₗ[F] V

abbrev Cyclic (n : ℕ) :=
  ∀ k, k ≤ n → ∀ x y : Rows F V k, Function.Injective x → Function.Injective y →
    Reply (mixedSet (action (Fin k → F) ρ) (End F (Fin k → F)) x y)

variable (solver : Cyclic ρ n) (U W : Submodule F V)

def withBases (b : IndexedBasis F U) (c : IndexedBasis F W) :
    Reply {g | U.map (ρ.act g).toLinearMap = W} := by
  obtain ⟨k,b⟩ := b
  obtain ⟨m,c⟩ := c
  by_cases h : k = m
  · subst m
    let r := solver k (rank_le b a) (frame b) (frame c) (frame_injective b) (frame_injective c)
    exact ⟨r.answer,r.sound.trans (label_set b ρ c),r.short⟩
  · exact ⟨none,(different b ρ c h).symm,fun _ h => by contradiction⟩

variable [DecidableEq F]

def solve := withBases ρ a solver U W (standardBasis a U) (standardBasis a W)

theorem solve_rows (x y : List V) (hx : rowSpan F x = U) (hy : rowSpan F y = W) :
    solve ρ a solver U W =
      withBases ρ a solver U W (explicitBasis a U x hx) (explicitBasis a W y hy) := by
  rw [explicitBasis_eq,explicitBasis_eq]
  rfl

omit [DecidableEq F] in
include a in
theorem dimension (k : ℕ) :
    finrank F (Rows F V k) = k*n := by
  unfold Rows
  rw [charge,finrank_eq_card_basis a,Fintype.card_fin,Module.finrank_pi,Fintype.card_fin]

end Stack

end Mixed
end GI.LogSquared.Positions
end

