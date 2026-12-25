module

public import GITheory.Algebra.Finite.Nonunit.Exists

@[expose] public section

/-!
# A singular difference in every characteristic

The zeroth component of a geometric sum is always minus one.
This detects the nonzero annihilator without dividing by the
twist order, which can be zero in the field.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)

variable [Finite K] [Finite L] {φ} {i m : ℕ} {y : B}

theorem disjoint (hi : 0 < i) (hu : i < finrank K L)
    (h : Twist φ i y) (hz : Twist φ 0 y) : y = 0 := by
  obtain ⟨a,ha⟩ := different i hi hu
  have hv := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)).map φ
  apply hv.mul_right_eq_zero.mp
  rw [map_sub,sub_mul,← h,(zero_iff φ y).mp hz,sub_self]

theorem pure (hi : 0 < i) (hu : i < finrank K L)
    (h : Twist φ i y) : component φ 0 y = 0 := by
  apply disjoint hi hu _ (component_twist φ 0 y)
  apply Twist.sum
  intro a _
  unfold terms
  simpa only [add_zero] using (h.scaled ((a : L)⁻¹ ^ (Nat.card K ^ 0))).mul (scalar φ a)

omit [Finite K] in
theorem component_sum (φ : L →ₐ[K] B) (s : Finset ℕ) (x : ℕ → B) :
    component φ 0 (∑ j ∈ s, x j) = ∑ j ∈ s, component φ 0 (x j) := by
  simp only [component,terms,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem geometric (hi : 0 < i) (hm : 0 < m) (he : i*m = finrank K L) (h : Twist φ i y) :
    component φ 0 (∑ j ∈ Finset.range m, y^j) = -1 := by
  rw [component_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm),pow_zero,constant]
  intro j hj hn
  apply pure (Nat.mul_pos hi (Nat.pos_of_ne_zero hn)) _ (h.power j)
  rw [← he]
  exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hi

theorem singular [Nontrivial B] (hi : 0 < i) (hu : i < finrank K L)
    (hm : 0 < m) (he : i*m = finrank K L) (h : Twist φ i y) (hy : y^m = 1) :
    y - 1 ≠ 0 ∧ ¬IsUnit (y - 1) := by
  constructor
  · intro hn
    have h1 := sub_eq_zero.mp hn
    rw [h1] at h
    exact one_ne_zero (disjoint hi hu h (by simp [Twist]))
  intro hv
  have hg := geometric hi hm he h
  have hz := mul_geom_sum y m
  rw [hy,sub_self] at hz
  rw [hv.mul_right_eq_zero.mp hz] at hg
  simp [component,terms] at hg

end GI.FiniteAlgebra.Nonunit
