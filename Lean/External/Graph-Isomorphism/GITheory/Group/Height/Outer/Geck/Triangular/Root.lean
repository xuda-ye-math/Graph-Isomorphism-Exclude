module

public import GITheory.Group.Height.Outer.Geck.Triangular.Transport

@[expose] public section

/-!
# Root degrees and their lines

In characteristic zero each nonzero degree supporting a nonzero
adjoint matrix is a root, and every such degree contributes a line.
The relevant equivalences act on the original integral weight lattice.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] [CharZero K] {A B : Mat b K} {μ : M}

theorem adjoint_root_of_ne (ha : A ∈ adjoint b K) (hd : Homogeneous μ A)
    (hn : A ≠ 0) (hμ : μ ≠ 0) : ∃ j, μ = P.root j := by
  obtain ⟨w,i,he⟩ := adjoint_to_simple ha hd hn hμ
  refine ⟨P.weylGroupToPerm w⁻¹ i,?_⟩
  rw [← P.weylGroup_apply_root,← he,inv_smul_smul]

theorem adjoint_root (ha : A ∈ adjoint b K) (hd : Homogeneous μ A)
    (hn : A ≠ 0) (_hc : μ ∈ rootCone b) (hμ : μ ≠ 0) : ∃ j, μ = P.root j :=
  adjoint_root_of_ne ha hd hn hμ

theorem adjoint_line_of_ne (ha : A ∈ adjoint b K) (hd : Homogeneous μ A)
    (hn : A ≠ 0) (hμ : μ ≠ 0) (hb : B ∈ adjoint b K) (hd' : Homogeneous μ B) :
    ∃ c : K, B = c • A := by
  by_cases hB : B = 0
  · exact ⟨0,by rw [hB,zero_smul]⟩
  obtain ⟨w,j,he⟩ := adjoint_to_simple ha hd hn hμ
  obtain ⟨g,hg,hw⟩ := adjoint_lift b K w
  have h₁ := hw.conj hd
  have h₂ := hw.conj hd'
  rw [he,← one_nsmul (P.root j)] at h₁ h₂
  obtain ⟨_,a,ha'⟩ := adjoint_simple (group_adjoint hg ha) h₁ (matrix_conj_ne_zero g hn)
    (by decide)
  obtain ⟨_,d,hb'⟩ := adjoint_simple (group_adjoint hg hb) h₂ (matrix_conj_ne_zero g hB)
    (by decide)
  have hne : a ≠ 0 := fun h => matrix_conj_ne_zero g hn (by rw [ha',h,zero_smul])
  refine ⟨d / a,matrix_conj_injective g ?_⟩
  change matrix g * B * matrix g⁻¹ = matrix g * ((d / a) • A) * matrix g⁻¹
  rw [Matrix.mul_smul,Matrix.smul_mul,ha',hb',smul_smul,div_mul_cancel₀ d hne]

theorem adjoint_line (i : ι) (ha : A ∈ adjoint b K) (hd : Homogeneous (P.root i) A)
    (hn : A ≠ 0) (hb : B ∈ adjoint b K) (hd' : Homogeneous (P.root i) B) :
    ∃ c : K, B = c • A :=
  adjoint_line_of_ne ha hd hn (P.ne_zero i) hb hd'

end GI.Geck.Bruhat
