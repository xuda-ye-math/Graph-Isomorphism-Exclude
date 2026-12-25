module

public import GITheory.Group.Height.Outer.Geck.Collect.Coordinates

@[expose] public section

/-!
# Inserting a root factor between two positive products

A term of height at least n has the same height-n entries after left
or right multiplication by a positive unipotent matrix. Consequently
one may recover a least-height change of coefficients in any order.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] {i j : ι} {g h x : Rep b K}

namespace Ordered

omit [P.IsReduced] [Fintype ι] in
private theorem weight_mem (i : Index b) : weight b i ∈ P.rootSpan ℤ := by
  cases i with
  | inl => exact Submodule.zero_mem _
  | inr j => exact root_span P j

omit [P.IsReduced] in
private theorem left_shift {μ : M} (hg : Supported (positiveShifts b) g) (hx : Starts μ x)
    (a c : Index b) (hne : ((matrix g - 1) * (matrix x - 1)) a c ≠ 0) :
    height b μ < height b (weight b a - weight b c) := by
  rw [Matrix.mul_apply] at hne
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ha,hc⟩ := mul_ne_zero_iff.mp hk
  have h₁ := positiveShifts_height b _ (hg a k ha)
  have h₂ := hx k c hc
  rw [height_sub b (weight_mem a) (weight_mem k)] at h₁
  rw [height_sub b (weight_mem k) (weight_mem c)] at h₂
  rw [height_sub b (weight_mem a) (weight_mem c)]
  omega

omit [P.IsReduced] in
private theorem insertion_piece {μ : M} (hg : Supported (positiveShifts b) g)
    (hh : Supported (positiveShifts b) h) (hx : Starts μ x) :
    piece μ (matrix (g * x * h) - 1) =
      piece μ (matrix (g * h) - 1) + piece μ (matrix x - 1) := by
  have hl := left_shift hg hx
  have hz : piece μ ((matrix g - 1) * (matrix x - 1)) = 0 := by
    ext a c
    rw [piece_apply,Matrix.zero_apply]
    split
    next he =>
      by_contra hn
      have hlt := hl a c hn
      rw [he] at hlt
      exact lt_irrefl _ hlt
    rfl
  have hd : matrix (g * x * h) - 1 = matrix (g * h) - 1 +
      (matrix x - 1) + (matrix g - 1) * (matrix x - 1) +
      (matrix x - 1) * (matrix h - 1) +
      (matrix g - 1) * (matrix x - 1) * (matrix h - 1) := by
    simp only [matrix_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  have hs := fun a c hne => positiveShifts_height b _ (hh a c hne)
  rw [hd,piece_add,piece_add,piece_add,piece_add,hz,
    piece_mul_zero_of_height hx hs,
    piece_mul_zero_of_height (fun a c hne => (hl a c hne).le) hs,
    add_zero,add_zero,add_zero]

theorem insert_read (C : Frame b K i) (hg : g ∈ (splitDatum b K).U)
    (hh : h ∈ (splitDatum b K).U) (hx : Starts (P.root i) x) :
    C.read (g * x * h) = C.read (g * h) + C.read x := by
  rw [C.read_piece (g*x*h),insertion_piece (upper_supported hg) (upper_supported hh) hx,
    C.read_piece (g*h),C.read_piece x,mul_add,add_mul,Matrix.add_apply]

end Ordered
end GI.Geck.Bruhat
end
