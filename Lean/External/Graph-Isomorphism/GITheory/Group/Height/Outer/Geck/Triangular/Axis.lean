module

public import GITheory.Group.Height.Outer.Geck.Weights.Nested
public import GITheory.Group.Height.Outer.Geck.Positive.Cone

@[expose] public section

/-!
# Bracket words on a simple root axis

All letters contribute nonnegative simple coordinates. A word on
one axis therefore repeats that one letter, and any such word of
length greater than one contains a zero bracket.
-/

namespace GI.Geck.Bruhat

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}

theorem degreeSum_mem (w : List b.support) (j : b.support) :
    degreeSum b w j ∈ rootCone b := by
  induction w with
  | nil => exact simple_mem j
  | cons k w hw => exact (rootCone b).add_mem (simple_mem k) hw

theorem height_degreeSum (w : List b.support) (j : b.support) :
    height b (degreeSum b w j) = w.length + 1 := by
  induction w with
  | nil => rw [degreeSum,height_simple]; simp
  | cons k w hw =>
    rw [degreeSum,height_add b (root_span P k) (cone_span (degreeSum_mem w j)),height_simple,hw]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem nested_axis {L : Type*} [LieRing L] (X : b.support → L)
    (i : b.support) (w : List b.support) (j : b.support)
    (hs : ∀ k : b.support, k ≠ i → coord b (degreeSum b w j) k = 0) :
    nested X w j = 0 ∨ (w = [] ∧ j = i) := by
  classical
  induction w with
  | nil =>
    refine Or.inr ⟨rfl,?_⟩
    by_contra hji
    have := hs j hji
    simp [degreeSum,coord_simple] at this
  | cons k w hw =>
    have ht (s : b.support) (hsi : s ≠ i) := hs s hsi
    simp only [degreeSum,coord_add b (root_span P k) (cone_span (degreeSum_mem w j)),
      coord_simple,Finsupp.add_apply] at ht
    have hk : k = i := by
      by_contra hki
      have h := ht k hki
      rw [Finsupp.single_eq_same] at h
      have := coord_nonneg (degreeSum_mem w j) k
      omega
    subst k
    have htail (s : b.support) (hsi : s ≠ i) : coord b (degreeSum b w j) s = 0 := by
      simpa [Finsupp.single_apply,hsi.symm] using ht s hsi
    left
    rcases hw htail with h|⟨rfl,rfl⟩
    · rw [nested,h,lie_zero]
    · rw [nested,nested,lie_self]

end GI.Geck.Bruhat
