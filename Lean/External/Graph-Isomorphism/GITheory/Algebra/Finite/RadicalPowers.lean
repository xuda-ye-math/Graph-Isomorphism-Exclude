module

public import GITheory.Algebra.Finite.Jacobson
public import Mathlib.RingTheory.Idempotents

@[expose] public section

/-!
# A dimension bound and idempotent powers

Powers of a nilpotent ideal strictly descend until zero. A sufficiently
large prime power therefore turns any representative of an idempotent
in the semisimple quotient into an idempotent in the original ring.
The Frobenius identity is proved in a commutative polynomial ring first,
so the algebra itself need not be commutative.
-/

namespace GI.FiniteAlgebra

open Module Polynomial

variable {A : Type*} [Ring A]

theorem strict_power {I : Ideal A} (hI : IsNilpotent I) {k : ℕ} (hk : I ^ k ≠ ⊥) :
    I ^ (k+1) < I ^ k := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) ?_
  intro h
  have he (n : ℕ) : I ^ (k+n) = I ^ k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc, Submodule.pow_succ, ih, ← Submodule.pow_succ, h]
  obtain ⟨n,hn⟩ := hI
  apply hk
  rw [← he n]
  exact eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_add_left n k)).trans hn.le)

variable (F : Type*) [Field F] [Algebra F A] [Module.Finite F A]

theorem nilpotence_bound {I : Ideal A} (hI : IsNilpotent I) :
    I ^ finrank F A = ⊥ := by
  have aux (k : ℕ) (hk : I ^ k ≠ ⊥) :
      finrank F ((I ^ k : Ideal A).restrictScalars F) + k ≤ finrank F A := by
    induction k with
    | zero => exact Submodule.finrank_le _
    | succ k ih =>
      have h : I ^ k ≠ ⊥ := fun e =>
        hk (eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans e.le))
      have ht := Submodule.finrank_lt_finrank_of_lt
        ((Submodule.restrictScalars_lt F).mpr (strict_power hI h))
      have hb := ih h
      omega
  by_contra hn
  have h := aux (finrank F A) hn
  have hz : finrank F ((I ^ finrank F A : Ideal A).restrictScalars F) = 0 := by omega
  apply hn
  apply Submodule.restrictScalars_injective F A A
  exact Submodule.finrank_eq_zero.mp hz

theorem jacobson_pow (A : Type*) [Ring A] [Algebra F A] [Module.Finite F A] :
    (Ring.jacobson A) ^ finrank F A = ⊥ := by
  let := IsArtinianRing.of_finite F A
  exact nilpotence_bound F IsSemiprimaryRing.isNilpotent

theorem jacobson_power_zero {x : A} (hx : x ∈ Ring.jacobson A) {n : ℕ}
    (hn : finrank F A ≤ n) : x ^ n = 0 := by
  have h := Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hx n)
  rw [jacobson_pow F A] at h
  exact h

variable {p : ℕ} [Fact p.Prime] [CharP F p]

include F in
omit [Module.Finite F A] in
theorem power_defect (x : A) (j : ℕ) :
    (x ^ 2 - x) ^ (p ^ j) = (x ^ (p ^ j)) ^ 2 - x ^ (p ^ j) := by
  have h := congrArg (aeval x) (sub_pow_char_pow (p := p) ((X : F[X]) ^ 2) X j)
  simp only [map_pow, map_sub, aeval_X] at h
  rw [h, pow_right_comm]

theorem idempotent_lift_power (x : A) (j : ℕ) (hj : finrank F A ≤ p ^ j)
    (hx : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson A) x)) :
    IsIdempotentElem (x ^ (p ^ j)) ∧
      Ideal.Quotient.mk (Ring.jacobson A) (x ^ (p ^ j)) =
        Ideal.Quotient.mk (Ring.jacobson A) x := by
  have h : x ^ 2 - x ∈ Ring.jacobson A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, pow_two, sub_eq_zero]
    exact hx
  have hz := jacobson_power_zero F h hj
  rw [power_defect F, pow_two, sub_eq_zero] at hz
  exact ⟨hz, (map_pow _ _ _).trans (hx.pow_eq (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩

theorem lift_idempotent (x : A)
    (hx : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson A) x)) :
    let n := p ^ (Nat.log 2 (finrank F A) + 1)
    IsIdempotentElem (x ^ n) ∧ Ideal.Quotient.mk (Ring.jacobson A) (x ^ n) =
      Ideal.Quotient.mk (Ring.jacobson A) x :=
  idempotent_lift_power F x _ ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)) hx

theorem lift_complete (A : Type*) [Ring A] [IsArtinianRing A] {ι : Type*} [Fintype ι]
    {e : ι → A ⧸ Ring.jacobson A} (he : CompleteOrthogonalIdempotents e) :
    ∃ a : ι → A, CompleteOrthogonalIdempotents a ∧
      (Ideal.Quotient.mk (Ring.jacobson A)) ∘ a = e := by
  refine CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker _ ?_ he
    (fun i => Ideal.Quotient.mk_surjective (e i))
  rw [Ideal.mk_ker]
  exact fun _ h => Radical.nilpotent_of_mem_jacobson h

end GI.FiniteAlgebra
