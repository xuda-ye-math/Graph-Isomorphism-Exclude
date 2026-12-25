module

public import GITheory.Group.Height.Outer.Geck.Line.Support
public import GITheory.Group.Height.Outer.Geck.Exponential.Induction

@[expose] public section

/-!
# The least nonzero weight of a triangular matrix

A product adds the two components up to and including the first
possible height of the left factor, provided the right factor has
only strictly positive shifts. The coefficient read at a root is
additive under the same hypotheses.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}
    {μ ν : M} {g h : Rep b K}

def positiveShifts (b : P.Base) : Set M :=
  {μ | μ ∈ rootCone b ∧ μ ≠ 0}

def Starts (μ : M) (g : Rep b K) : Prop :=
  ∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j)

omit [Fintype ι] [P.IsReduced] in
theorem positiveShifts_add (b : P.Base) :
    ∀ x ∈ positiveShifts b, ∀ y ∈ positiveShifts b, x+y ∈ positiveShifts b := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  refine ⟨(rootCone b).add_mem hx hy,fun h => ?_⟩
  exact hx' (cone_antisymm hx (by rw [neg_eq_of_add_eq_zero_right h]; exact hy))

omit [Fintype ι] [P.IsReduced] in
theorem positiveShifts_height (b : P.Base) :
    ∀ x ∈ positiveShifts b, 0 < height b x := fun _ h => height_pos h.1 h.2

omit [P.IsReduced] in
theorem Supported.of_piece {S : Set M} (hg : Supported S g)
    (h : piece μ (matrix g - 1) ≠ 0) : μ ∈ S := by
  by_contra hn
  apply h
  ext i j
  rw [piece_apply,Matrix.zero_apply]
  split
  next he =>
    by_contra hne
    exact hn (he ▸ hg i j hne)
  rfl

omit [P.IsReduced] in
theorem Starts.of_positive (hg : Supported (positiveShifts b) g) (hμ : height b μ ≤ 1) :
    Starts μ g := by
  intro i j he
  have hp := positiveShifts_height b _ (hg i j he)
  omega

omit [P.IsReduced] in
theorem Starts.mono (hg : Starts μ g) (hv : height b ν ≤ height b μ) :
    Starts ν g := fun i j he => hv.trans (hg i j he)

omit [P.IsReduced] in
theorem Starts.mul_piece (hg : Starts μ g) (hh : Supported (positiveShifts b) h) :
    piece μ (matrix (g*h) - 1) = piece μ (matrix g - 1) + piece μ (matrix h - 1) := by
  have he : matrix (g*h) - 1 =
      (matrix g - 1) * (matrix h - 1) + (matrix g - 1) + (matrix h - 1) := by
    rw [matrix_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [he,piece_add,piece_add,piece_mul_zero_of_height hg
    (fun i j hne => positiveShifts_height b _ (hh i j hne)),zero_add]

theorem Starts.mul_read (hg : Starts (P.root j) g) (hh : Supported (positiveShifts b) h)
    (C : Frame b K j) : C.read (g*h) = C.read g + C.read h := by
  rw [C.read_piece (g*h),hg.mul_piece hh,C.read_piece g,C.read_piece h,
    mul_add,add_mul,Matrix.add_apply]

namespace Frame

variable (C : Frame b K j) (hj : b.IsPos j)

include hj

theorem positive_support (a : K) : Supported (positiveShifts b) (C.element a) :=
  C.support_of_closed (positiveShifts_add b) ⟨(root_mem_iff _ _).mpr hj,P.ne_zero j⟩ a

theorem starts (a : K) : Starts (P.root j) (C.element a) := by
  intro u v he
  obtain ⟨n,hn,hh⟩ := C.support a u v he
  rw [hh,height_nsmul b (root_span P _),height_root]
  exact le_mul_of_one_le_left hj.le (by omega)

theorem element_piece [CharZero K] (a : K) (hv : height b ν ≤ height b (P.root j)) :
    piece ν (matrix (C.element a) - 1) = piece ν (a • C.generator) := by
  have hh : 0 < height b (P.root j) := by rw [height_root]; exact hj
  have h2 : (2:ℕ) • P.root j ≠ ν := by
    intro he
    rw [← he,height_nsmul b (root_span P _)] at hv
    omega
  have h3 : (3:ℕ) • P.root j ≠ ν := by
    intro he
    rw [← he,height_nsmul b (root_span P _)] at hv
    omega
  rw [C.delta,piece_add,piece_add,(C.second_degree.smul _).piece_zero h2,
    (C.third_degree.smul _).piece_zero h3,add_zero,add_zero]

theorem cancel [CharZero K] (hg : g ∈ group b K) (hs : Supported (positiveShifts b) g)
    (hl : Starts (P.root j) g) :
    let t := C.element (-C.read g) * g
    piece (P.root j) (matrix t - 1) = 0 ∧ ∀ ν, height b ν ≤ height b (P.root j) →
      ν ≠ P.root j → piece ν (matrix t - 1) = piece ν (matrix g - 1) := by
  have he := C.leading (leading_mem_of_height hg (P.ne_zero j) ((root_mem_iff b j).mpr hj) hl)
  constructor
  · rw [(C.starts hj _).mul_piece hs,C.element_piece hj _ le_rfl,
      (C.generator_degree.smul _).piece_eq,he,neg_smul,neg_add_cancel]
  intro ν hv hn
  rw [((C.starts hj _).mono hv).mul_piece hs,C.element_piece hj _ hv,
    (C.generator_degree.smul _).piece_zero hn.symm,zero_add]

end Frame
end GI.Geck.Bruhat
