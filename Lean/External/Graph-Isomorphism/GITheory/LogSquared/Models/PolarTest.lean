module

public import GITheory.LogSquared.Models.Arrays

@[expose] public section

/-!
# Testing the polar radical by the original quadratic function
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical.Twist.Data

variable {m : ℕ} [DecidableEq F]

def value (A : Matrix (Fin m) (Fin m) F) (x : Fin m → F) :=
  x ⬝ᵥ A *ᵥ x

def polarTest (u : List F) (A : Matrix (Fin m) (Fin m) F) : Bool :=
  let v := tuples u m
  v.all fun x =>
    !(v.all fun y => decide (value A (x+y) - value A x - value A y = 0)) || decide (x = 0)

omit [DecidableEq F] in
theorem polar_iff {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) : Q.polarBilin.Nondegenerate ↔
      ∀ x, (∀ y, Q (x+y) - Q x - Q y = 0) → x = 0 := by
  refine (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot (B := Q.polarBilin)).trans ?_
  rw [LinearMap.ker_eq_bot']
  exact forall_congr' fun x =>
    imp_congr (show Q.polarBilin x = 0 ↔ ∀ y, Q (x+y) - Q x - Q y = 0 from
      ⟨fun h y => LinearMap.congr_fun h y, fun h => LinearMap.ext h⟩) Iff.rfl

theorem polarTest_iff {u : List F} (hu : ∀ x, x ∈ u) (A : Matrix (Fin m) (Fin m) F) :
    polarTest u A = true ↔ (quadratic A).polarBilin.Nondegenerate := by
  simp only [polarTest, List.all_eq_true, tuples_all hu, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, polar_iff, quadratic_apply,
    or_iff_not_imp_left,not_not]
  rfl

def formCandidates (u : List F) (m : ℕ) := (arrays u m).filter (polarTest u)

theorem formCandidates_spec {u : List F} (hu : ∀ x, x ∈ u)
    (Q : QuadraticForm F (Fin m → F)) :
    (∃ A ∈ formCandidates u m, quadratic A = Q) ↔ Q.polarBilin.Nondegenerate := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact (polarTest_iff hu A).mp (List.mem_filter.mp hA).2
  · intro hq
    obtain ⟨A,hA,rfl⟩ := quadratic_all hu Q
    exact ⟨A,List.mem_filter.mpr ⟨hA,(polarTest_iff hu A).mpr hq⟩,rfl⟩

end GI.LogSquared.Models

