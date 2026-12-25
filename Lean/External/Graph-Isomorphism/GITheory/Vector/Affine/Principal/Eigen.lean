module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section

/-!
# Independence of joint eigenvectors

Different indices can be separated by different operators. No choice of
one diagonal operator with a large spectrum is needed.
-/

namespace GI.Vector.Affine.Slots

open Module

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : J → End F V) (v : I → V) (a : I → J → F)
    (hn : ∀ i, v i ≠ 0) (ha : Function.Injective a)
    (he : ∀ i j, T j (v i) = a i j • v i)

include hn ha he

theorem eigen_zero (s : Finset I) (x : I → F) (h : ∑ i ∈ s, x i • v i = 0)
    (k : I) (hk : k ∈ s) : x k = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hs : ∀ i ∈ s, i = k
    · rw [Finset.sum_eq_single_of_mem k hk (fun i hi hne => (hne (hs i hi)).elim)] at h
      exact (smul_eq_zero.mp h).resolve_right (hn k)
    push Not at hs
    obtain ⟨i,hi,hne⟩ := hs
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (ha.ne hne.symm)
    let y (l : I) := x l * (a l j - a i j)
    have hy : ∑ l ∈ s.erase i, y l • v l = 0 := by
      have ht (l : I) :
          y l • v l = T j (x l • v l) - a i j • (x l • v l) := by
        rw [map_smul,he,smul_comm (a i j),← smul_sub,← sub_smul,mul_smul]
      rw [Finset.sum_erase_eq_sub hi,show y i = 0 by simp [y],zero_smul,sub_zero]
      simp only [ht,Finset.sum_sub_distrib,← map_sum,← Finset.smul_sum,h,map_zero,smul_zero,
        sub_zero]
    have h₀ := ih _ (Finset.erase_ssubset hi) y hy (Finset.mem_erase.mpr ⟨hne.symm,hk⟩)
    exact (mul_eq_zero.mp h₀).resolve_right (sub_ne_zero.mpr hj)

theorem joint_independent : LinearIndependent F v :=
  linearIndependent_iff'.mpr fun s x h k hk => eigen_zero T v a hn ha he s x h k hk

end GI.Vector.Affine.Slots
