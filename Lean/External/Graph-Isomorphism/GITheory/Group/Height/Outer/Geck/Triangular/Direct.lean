module

public import GITheory.Group.Height.Outer.Geck.Triangular.Axis

@[expose] public section

/-!
# Directness of the triangular sum

The three matrix spaces have disjoint supports detected by the
integral heights of the differences of their row and column weights.
This remains true even when those integers coincide in the field.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} {K : Type*} [Field K] {A : Mat b K}

theorem degree_of_span {s : Set (Mat b K)} {p : M → Prop}
    (hs : ∀ x ∈ s, ∃ μ, Homogeneous μ x ∧ p μ)
    (ha : A ∈ Submodule.span K s) (i j : Index b) (hn : A i j ≠ 0) :
    p (weight b i - weight b j) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ,hd,hp⟩ := hs x hx
    rwa [hd i j hn]
  | zero => exact (hn rfl).elim
  | add x y _ _ hx hy =>
    by_cases h : x i j = 0
    · exact hy (by simpa [h] using hn)
    exact hx h
  | smul a x _ hx => exact hx (fun h => hn (by rw [Matrix.smul_apply,h,smul_zero]))

variable [Fintype ι]

theorem triangular_zero {D X Y : Mat b K}
    (hd : D ∈ Submodule.span K (Set.range (H K)))
    (hx : X ∈ Submodule.span K {x | ∃ w i, nested (E K) w i = x})
    (hy : Y ∈ Submodule.span K {x | ∃ w i, nested (F K) w i = x})
    (hz : D + X + Y = 0) : D = 0 ∧ X = 0 ∧ Y = 0 := by
  have h (i j : Index b) : D i j = 0 ∧ X i j = 0 ∧ Y i j = 0 := by
    let z := height b (weight b i - weight b j)
    have d : D i j ≠ 0 → z = 0 := by
      refine degree_of_span (p := fun μ => height b μ = 0) ?_ hd i j
      rintro _ ⟨k,rfl⟩
      exact ⟨0,H_degree k,height_zero b⟩
    have x : X i j ≠ 0 → 0 < z := by
      refine degree_of_span (p := fun μ => 0 < height b μ) ?_ hx i j
      rintro _ ⟨w,k,rfl⟩
      exact ⟨_,positive_nested w k,by rw [height_degreeSum]; omega⟩
    have y : Y i j ≠ 0 → z < 0 := by
      refine degree_of_span (p := fun μ => height b μ < 0) ?_ hy i j
      rintro _ ⟨w,k,rfl⟩
      exact ⟨_,negative_nested w k,by
        rw [height_neg b (cone_span (degreeSum_mem w k)),height_degreeSum]; omega⟩
    have e : D i j + X i j + Y i j = 0 := congrArg (fun A : Mat b K => A i j) hz
    rcases lt_trichotomy z 0 with h|h|h
    · have hd' := not_ne_iff.mp (mt d h.ne)
      have hx' := not_ne_iff.mp (mt x (not_lt_of_ge h.le))
      exact ⟨hd',hx',by simpa [hd',hx'] using e⟩
    · have hx' := not_ne_iff.mp (mt x (not_lt_of_ge h.le))
      have hy' := not_ne_iff.mp (mt y (not_lt_of_ge h.ge))
      exact ⟨by simpa [hx',hy'] using e,hx',hy'⟩
    · have hd' := not_ne_iff.mp (mt d h.ne')
      have hy' := not_ne_iff.mp (mt y (not_lt_of_ge h.le))
      exact ⟨hd',by simpa [hd',hy'] using e,hy'⟩
  exact ⟨Matrix.ext fun i j => (h i j).1,Matrix.ext fun i j => (h i j).2.1,
    Matrix.ext fun i j => (h i j).2.2⟩

end GI.Geck.Bruhat
