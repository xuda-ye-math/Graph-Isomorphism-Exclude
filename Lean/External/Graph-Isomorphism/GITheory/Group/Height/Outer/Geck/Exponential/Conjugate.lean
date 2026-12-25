module

public import GITheory.Group.Height.Outer.Geck.Exponential.Support
public import GITheory.Group.Height.Outer.Geck.Weights.Move

@[expose] public section

/-!
# Transport of full weight projections by a Weyl representative

Every nonzero entry of a conjugate comes from an entry with the
corresponding original shift. This transports the support of a group
element and identifies individual weight projections of any matrix.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι] {C : Set M}
    {w : P.weylGroup} {g x : Rep b K}

theorem Moves.conjugate_entry (hg : Moves w g) {A : Mat b K} {i j : Index b}
    (h : (matrix g * A * matrix (g⁻¹)) i j ≠ 0) :
    ∃ k l, A k l ≠ 0 ∧ weight b i - weight b j = w • (weight b k - weight b l) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hl
  rw [Matrix.mul_apply] at h₁
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hk
  refine ⟨k,l,h₄,?_⟩
  rw [smul_sub,hg i k h₃,hg.inv l j h₂,smul_inv_smul]

theorem Supported.conj (hx : Supported C x) (hg : Moves w g) :
    Supported ((w • ·) '' C) (g*x*g⁻¹) := by
  intro i j h
  have he : matrix (g*x*g⁻¹) - 1 = matrix g * (matrix x - 1) * matrix (g⁻¹) := by
    rw [matrix_mul,matrix_mul,mul_sub,mul_one,sub_mul,← matrix_mul g (g⁻¹),
      mul_inv_cancel,matrix_one]
  rw [he] at h
  obtain ⟨k,l,ha,hw⟩ := hg.conjugate_entry h
  exact ⟨_,hx k l ha,hw.symm⟩

theorem Moves.piece_conj (hg : Moves w g) (μ : M) (A : Mat b K) :
    piece (w • μ) (matrix g * A * matrix (g⁻¹)) =
      matrix g * piece μ A * matrix (g⁻¹) := by
  let B := A - piece μ A
  have hz : piece (w • μ) (matrix g * B * matrix (g⁻¹)) = 0 := by
    ext i j
    rw [piece_apply,Matrix.zero_apply]
    split
    next h =>
      by_contra hn
      obtain ⟨k,l,hb,hw⟩ := hg.conjugate_entry hn
      have he : weight b k - weight b l = μ := MulAction.injective w (hw.symm.trans h)
      exact hb (by dsimp only [B]; rw [Matrix.sub_apply,piece_apply,ite_eq_left he,sub_self])
    rfl
  have he : matrix g * A * matrix (g⁻¹) =
      matrix g * piece μ A * matrix (g⁻¹) + matrix g * B * matrix (g⁻¹) := by
    dsimp only [B]
    rw [mul_sub,sub_mul]
    abel
  rw [he,piece_add,hz,add_zero]
  exact (hg.conj (piece_homogeneous μ A)).piece_eq

end GI.Geck.Bruhat
