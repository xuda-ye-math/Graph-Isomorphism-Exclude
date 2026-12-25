module

public import GITheory.Group.Height.Outer.Geck.Exponential.Adjoint
public import GITheory.Group.Height.Outer.Geck.Weights.Nested
public import GITheory.Group.Height.Outer.Geck.Positive.Root

@[expose] public section

/-!
# Recovering a leading weight from the adjoint action

If X is the difference of a group element from the identity, the
commutator of H with X, multiplied by the inverse group element,
lies in the Lie algebra. At the first positive height, multiplication
by that inverse leaves every piece unchanged. A simple coroot with
positive pairing then recovers the desired piece of X.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} {μ : M}
    {K : Type*} [Field K] {A B : Mat b K}

private theorem index_span (i : Index b) : weight b i ∈ P.rootSpan ℤ := by
  cases i with
  | inl => exact Submodule.zero_mem _
  | inr j => exact root_span P j

variable [Fintype ι]

theorem piece_mul_zero_of_height
    (hA : ∀ i j, A i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j))
    (hB : ∀ i j, B i j ≠ 0 → 0 < height b (weight b i - weight b j)) :
    piece μ (A*B) = 0 := by
  ext i j
  rw [piece_apply,Matrix.zero_apply]
  split
  next hij =>
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have h₁ := hA i k ha
    have h₂ := hB k j hb
    have h₃ := congrArg (height b) hij
    rw [height_sub b (index_span i) (index_span k)] at h₁
    rw [height_sub b (index_span k) (index_span j)] at h₂
    rw [height_sub b (index_span i) (index_span j)] at h₃
    omega
  rfl

theorem H_bracket_entry (k : b.support) (A : Mat b K) (i j : Index b) :
    (H K k * A - A * H K k) i j =
      (P.coroot' k (weight b i - weight b j) : K) * A i j := by
  have hd : H K k = Matrix.diagonal (fun t => (P.coroot' k (weight b t) : K)) := by
    ext t u
    by_cases he : t = u
    · subst u
      rw [H_entry,Matrix.diagonal_apply_eq]
    simp [H,GeckConstruction.h_eq_diagonal,Matrix.diagonal_apply_ne _ he]
  rw [hd,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,map_sub,Int.cast_sub,
    sub_mul,mul_comm (A i j)]

theorem H_bracket_piece (k : b.support) (A : Mat b K) (μ : M) :
    piece μ (H K k * A - A * H K k) = (P.coroot' k μ : K) • piece μ A := by
  ext i j
  rw [piece_apply,H_bracket_entry,Matrix.smul_apply,piece_apply,smul_eq_mul]
  split
  next h => rw [h]
  rw [mul_zero]

variable [P.IsReduced] [CharZero K] {g : Rep b K}

theorem leading_mem (hg : g ∈ group b K) (hμ : μ ≠ 0) (hc : μ ∈ rootCone b)
    (h : ∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j))
    (h' : ∀ i j, (matrix (g⁻¹) - 1) i j ≠ 0 →
      height b μ ≤ height b (weight b i - weight b j)) :
    piece μ (matrix g - 1) ∈ adjoint b K := by
  obtain ⟨k,hk⟩ := weight_nonzero hμ hc
  let X := matrix g - 1
  let C := H K k * X - X * H K k
  have hC (i j : Index b) (hn : C i j ≠ 0) :
      height b μ ≤ height b (weight b i - weight b j) := by
    dsimp only [C] at hn
    rw [H_bracket_entry] at hn
    exact h i j (mul_ne_zero_iff.mp hn).2
  have hm : C * matrix (g⁻¹) ∈ adjoint b K := by
    have he : C = H K k * matrix g - matrix g * H K k := by
      dsimp only [C,X]
      rw [mul_sub,sub_mul,mul_one,one_mul]
      abel
    rw [he,sub_mul,mul_assoc (H K k),← matrix_mul,mul_inv_cancel,matrix_one,mul_one]
    exact (adjoint b K).sub_mem (H_mem K k) (group_adjoint hg (H_mem K k))
  have hz : piece μ (C * (matrix (g⁻¹) - 1)) = 0 :=
    piece_mul_zero_of_height hC (fun i j hn => (height_pos hc hμ).trans_le (h' i j hn))
  have he : C * matrix (g⁻¹) = C + C * (matrix (g⁻¹) - 1) := by
    rw [mul_sub,mul_one]
    abel
  have ht := piece_mem_adjoint hm μ
  rw [he,piece_add,hz,add_zero,H_bracket_piece] at ht
  have hn : (P.coroot' k μ : K) ≠ 0 := by exact_mod_cast hk.ne'
  have hu := (adjoint b K).smul_mem (P.coroot' k μ : K)⁻¹ ht
  rwa [inv_smul_smul₀ hn] at hu

end GI.Geck.Bruhat
