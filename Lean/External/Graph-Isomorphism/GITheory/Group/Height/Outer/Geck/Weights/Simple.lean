module

public import GITheory.Group.Height.Outer.Geck.Weights.Basic
public import GITheory.Group.Height.Outer.Geck.Triangular.Basic

@[expose] public section

/-!
# Degrees of the simple integral operators

The signs of the simple degrees follow directly from Geck's four
blocks. The Cartan row opposite a simple root has unit coefficient,
which gives a division-free way of reading root parameters.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]

variable [Fintype ι]

omit [Fintype ι] in
theorem H_entry (i : b.support) (j : Index b) :
    H K i j j = (P.coroot' i (weight b j) : K) := by
  cases j with
  | inl j => simp [H,GeckConstruction.h]
  | inr j =>
    have he : P.pairingIn ℤ j i = P.pairing j i := P.algebraMap_pairingIn ℤ _ _
    simp [H,GeckConstruction.h,he]

omit [Fintype ι] in
theorem H_degree (i : b.support) : Homogeneous 0 (H K i) := by
  intro j k h
  by_cases he : j = k
  · simp [he]
  exact (h (by simp [H,GeckConstruction.h_eq_diagonal,Matrix.diagonal_apply_ne _ he])).elim

theorem E_degree (i : b.support) : Homogeneous (P.root i) (E K i) := by
  let _ := P.indexNeg
  rintro (j|j) (k|k) h
  · simp [E,GeckConstruction.e] at h
  · have : k = P.reflectionPerm i i := by
      by_contra hn
      exact h (by simp [E,GeckConstruction.e,hn])
    simp [this]
  · have : j = i.val := by
      by_contra hn
      exact h (by simp [E,GeckConstruction.e,hn])
    simp [this]
  have he : P.root j = P.root i + P.root k := by
    by_contra hn
    exact h (by simp [E,GeckConstruction.e,hn])
  simp [he]

theorem F_degree (i : b.support) : Homogeneous (-P.root i) (F K i) := by
  let _ := P.indexNeg
  rintro (j|j) (k|k) h
  · simp [F,GeckConstruction.f] at h
  · have : k = i.val := by
      by_contra hn
      exact h (by simp [F,GeckConstruction.f,hn])
    simp [this]
  · have : j = P.reflectionPerm i i := by
      by_contra hn
      exact h (by simp [F,GeckConstruction.f,hn])
    simp [this]
  have he : P.root j = P.root k - P.root i := by
    by_contra hn
    exact h (by simp [F,GeckConstruction.f,hn])
  simp [he]

theorem E_pivot (i : b.support) :
    E K i (.inl i) (.inr (P.reflectionPerm i i)) = 1 := by
  simp [E,GeckConstruction.e]

theorem F_pivot (i : b.support) : F K i (.inl i) (.inr i) = 1 := by
  simp [F,GeckConstruction.f]

end GI.Geck.Bruhat
