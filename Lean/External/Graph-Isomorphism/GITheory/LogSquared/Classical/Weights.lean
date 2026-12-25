module

public import GITheory.LogSquared.Classical.Twist
public import GITheory.Algebra.Finite.Projective

@[expose] public section

/-!
# Character filters on the endomorphism space

The inverse weight is obtained by interchanging the two parameters.
No diagonalization or division is needed for the filter identities.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Multiplicative

variable {U Z K : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K] (D : Data U Z K)

theorem weight_add (z t w : U) : D.weight (z+t) w = D.weight z w * D.weight t w := by
  unfold weight
  rw [map_add (D.c w),map_add D.c,AddMonoidHom.add_apply,add_sub_add_comm,
    ofAdd_add,map_mul,Units.val_mul]

theorem weight_flip (z w : U) : D.weight z w * D.weight w z = 1 := by
  unfold weight
  rw [← Units.val_mul,← map_mul,← ofAdd_add,sub_add_sub_cancel,sub_self,ofAdd_zero,
    map_one,Units.val_one]

theorem weight_zero (z : U) : D.weight z 0 = 1 := by
  simp [weight]

theorem weight_sum [Fintype U] (w : U) (hw : w ≠ 0) : ∑ z : U, D.weight z w = 0 := by
  obtain ⟨t,ht⟩ := D.detect w hw
  have hne : D.weight t w ≠ 1 := by
    intro h
    have he := D.weight_flip t w
    rw [h,one_mul] at he
    exact ht (Units.ext he)
  have he : D.weight t w * ∑ z : U, D.weight z w = ∑ z : U, D.weight z w := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft t) _ _ fun z => (D.weight_add t z w).symm
  apply (mul_eq_zero.mp (show (D.weight t w - 1) * ∑ z : U, D.weight z w = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hne)

variable {V : Type*} [AddCommGroup V] [Module K V] (A : U → (V ≃ₗ[K] V))

theorem compose (ha : D.Acts A) (w u : U) (T : End K V) :
    (A w).conj ((A u).conj T) = (A (w+u)).conj T := by
  have h := GI.FiniteAlgebra.ProjectiveRight.conj_proportional
    (e := (A u).trans (A w)) (f := A (w+u)) (c := D.phase w u) (ha w u) T
  rw [← LinearEquiv.conj_trans] at h
  exact h

theorem origin (ha : D.Acts A) (T : End K V) : (A 0).conj T = T := by
  apply (A 0).conj.injective
  rw [D.compose A ha,zero_add]

variable [Fintype U]

def component (T : End K V) (z : U) : End K V :=
  ∑ w : U, D.weight w z • (A w).conj T

theorem rebuild (ha : D.Acts A) (T : End K V) :
    ∑ z : U, D.component A T z = (Fintype.card U : K) • T := by
  unfold component
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · simp [weight,D.origin A ha]
  · intro w _ hw
    have he : ∑ z : U, D.weight w z = 0 := by
      have h (z : U) : D.weight w z = D.weight (-z) w := by
        simp only [weight,map_neg D.c,AddMonoidHom.neg_apply,map_neg (D.c w),neg_sub_neg]
      simp_rw [h]
      exact (Fintype.sum_equiv (Equiv.neg U) _ (fun z => D.weight z w) (fun _ => rfl)).trans
        (D.weight_sum w hw)
    rw [he,zero_smul]

theorem component_eigen (ha : D.Acts A) (T : End K V) (z u : U) :
    (A u).conj (D.component A T z) = D.weight z u • D.component A T z := by
  rw [component,map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro w
  change (A u).conj _ = D.weight z u • D.weight (u+w) z • (A (u+w)).conj T
  rw [map_smul,D.compose A ha,D.weight_add,smul_smul,← mul_assoc,D.weight_flip,one_mul]

end GI.LogSquared.Classical.Twist.Data

