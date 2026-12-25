module

public import GITheory.Group.Height.Outer.Geck.Exponential.Leading

@[expose] public section

/-!
# The height bound for the inverse is automatic

In each nonempty column of the inverse minus the identity, select
an entry of smallest height. Multiplication by the original strictly
increasing difference contributes zero there. The chosen entry is
therefore the negative of the original difference at that position.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} {μ : M}
    {K : Type*} [Field K] [Fintype ι] {g : Rep b K}

theorem inverse_height {n : ℤ} (hn : 0 < n)
    (h : ∀ i j, (matrix g - 1) i j ≠ 0 → n ≤ height b (weight b i - weight b j)) :
    ∀ i j, (matrix (g⁻¹) - 1) i j ≠ 0 → n ≤ height b (weight b i - weight b j) := by
  let X := matrix g - 1
  let Y := matrix (g⁻¹) - 1
  have he : X * Y + X + Y = 0 := by
    dsimp only [X,Y]
    rw [sub_mul,mul_sub,mul_one,one_mul,← matrix_mul,mul_inv_cancel,matrix_one]
    abel
  have hs (i : Index b) : weight b i ∈ P.rootSpan ℤ := by
    cases i with
    | inl => exact Submodule.zero_mem _
    | inr k => exact root_span P k
  intro i j hij
  let t := Finset.univ.filter (fun k => Y k j ≠ 0)
  have hi : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_min_image t
    (fun k => height b (weight b k - weight b j)) ⟨i,hi⟩
  apply le_trans _ (hm i hi)
  have hz : (X*Y) r j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_contra hk
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hk
    have h₁ := h r k hx
    have h₂ := hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    rw [height_sub b (hs r) (hs k)] at h₁
    rw [height_sub b (hs r) (hs j),height_sub b (hs k) (hs j)] at h₂
    omega
  apply h r j
  intro hx
  have he' := congrArg (fun A : Mat b K => A r j) he
  change X r j = 0 at hx
  simp only [Matrix.add_apply,Matrix.zero_apply,hz,hx,zero_add] at he'
  exact (Finset.mem_filter.mp hr).2 he'

theorem leading_mem_of_height [P.IsReduced] [CharZero K] (hg : g ∈ group b K)
    (hμ : μ ≠ 0) (hc : μ ∈ rootCone b)
    (h : ∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j)) :
    piece μ (matrix g - 1) ∈ adjoint b K :=
  leading_mem hg hμ hc h (inverse_height (height_pos hc hμ) h)

end GI.Geck.Bruhat
