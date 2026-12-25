module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitSupport
public import GITheory.Group.Height.Outer.Geck.Weyl.Projection

@[expose] public section

/-!
# The monomial representative of a split Bruhat cell

A monomial element carries each weight block to its Weyl image.
Left or right multiplication by the positive subgroup preserves the
entries on these blocks. Comparing a nonzero column entry on the two
sides of an equality forces the relative Weyl element to preserve
positive roots. The chamber criterion then identifies the Weyl
elements. A second comparison gives equality of all matrix entries,
including those in the Cartan block.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι]
    {K : Type*} [Field K] {u v g : Rep b K} {w : P.weylGroup}

theorem column_nonzero (g : Rep b K) (j : Index b) : ∃ i, matrix g i j ≠ 0 := by
  have he : (matrix g⁻¹ * matrix g) j j ≠ 0 := by
    rw [← matrix_mul,inv_mul_cancel,matrix_one,Matrix.one_apply_eq]
    exact one_ne_zero
  rw [Matrix.mul_apply] at he
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨i,(mul_ne_zero_iff.mp hi).2⟩

variable [P.IsReduced]

theorem upper_height_le (hu : u ∈ (splitDatum b K).U)
    (i j : Index b) (he : matrix u i j ≠ 0) :
    height b (weight b j) ≤ height b (weight b i) := by
  by_cases hij : i = j
  · rw [hij]
  exact (split_upper hu i j (by simpa [hij] using he)).le

theorem upper_left_entry (hu : u ∈ (splitDatum b K).U) (hg : Moves w g)
    (i j : Index b) (hij : weight b i = w • weight b j) :
    matrix (u * g) i j = matrix g i j := by
  have hd : matrix (u * g) - matrix g = (matrix u - 1) * matrix g := by
    rw [matrix_mul,sub_mul,one_mul]
  rw [← sub_eq_zero,← Matrix.sub_apply,hd,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra hn
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
  exact (split_upper hu i k hl).ne (congrArg (height b) ((hg k j hr).trans hij.symm))

theorem upper_right_entry (hu : u ∈ (splitDatum b K).U) (hg : Moves w g)
    (i j : Index b) (hij : weight b i = w • weight b j) :
    matrix (g * u) i j = matrix g i j := by
  have hd : matrix (g * u) - matrix g = matrix g * (matrix u - 1) := by
    rw [matrix_mul,mul_sub,mul_one]
  rw [← sub_eq_zero,← Matrix.sub_apply,hd,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra hn
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
  have hkj : weight b j = weight b k := by
    simpa only [inv_smul_smul] using congrArg (w⁻¹ • ·) (hij.symm.trans (hg i k hl))
  exact (split_upper hu k j hr).ne (congrArg (height b) hkj)

theorem relative_weyl_one (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (n n' : monomial b K) (he : u * n.val = n'.val * v) :
    (weylHom b K n')⁻¹ * weylHom b K n = 1 := by
  apply weyl_eq_one_of_pos b
  intro j hj
  obtain ⟨i,hi⟩ := column_nonzero n.val (.inr j)
  have hw := moves_of_mem n i (.inr j) hi
  have hp := upper_left_entry hu (moves_of_mem n) i (.inr j) hw
  rw [he,matrix_mul,Matrix.mul_apply] at hp
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.trans_ne hi)
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hk
  have hk' : weight b k = ((weylHom b K n')⁻¹ * weylHom b K n) • P.root j := by
    rw [mul_smul,← weight_inr (b := b) j,← hw,moves_of_mem n' i k hl,inv_smul_smul]
  have hle := upper_height_le hv k (.inr j) hr
  rw [hk',P.weylGroup_apply_root,weight_inr,height_root,height_root] at hle
  exact lt_of_lt_of_le hj hle

theorem monomial_unique (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (n n' : monomial b K) (he : u * n.val = n'.val * v) : n = n' := by
  have hw := inv_mul_eq_one.mp (relative_weyl_one hu hv n n' he)
  have hm : Moves (weylHom b K n) n'.val := hw ▸ moves_of_mem n'
  apply Subtype.ext
  apply matrix_injective
  ext i j
  by_cases hij : weight b i = weylHom b K n • weight b j
  · rw [← upper_left_entry hu (moves_of_mem n) i j hij,he,upper_right_entry hv hm i j hij]
  exact (not_ne_iff.mp (mt (moves_of_mem n i j) hij)).trans
    (not_ne_iff.mp (mt (hm i j) hij)).symm

end GI.Geck.Bruhat
