module

public import GITheory.Group.Height.Outer.Geck.Exponential.Conjugate

@[expose] public section

/-!
# Finite induction by removing a weight of least height

A step may introduce arbitrary pieces at higher weights. Charge every
possible matrix shift that occurs or is strictly above some occurring
shift. Removing a least shift and preserving all other pieces up to
that height strictly decreases the charge, including in a tie.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι] {g h : Rep b K} {μ : M}

private def shifts (b : P.Base) : Finset M :=
  Finset.univ.image (fun p : Index b × Index b => weight b p.1 - weight b p.2)

private def active (g : Rep b K) : Finset M :=
  (shifts b).filter (fun ν => piece ν (matrix g - 1) ≠ 0)

private theorem active_iff : μ ∈ active g ↔ piece μ (matrix g - 1) ≠ 0 := by
  rw [active,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra hn
  apply h
  ext i j
  rw [piece_apply,Matrix.zero_apply]
  exact ite_eq_right (fun he => hn (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,he⟩))

private theorem active_entry {i j : Index b} (h : (matrix g - 1) i j ≠ 0) :
    weight b i - weight b j ∈ active g := by
  apply active_iff.mpr
  intro h₀
  have he := congrArg (fun A : Mat b K => A i j) h₀
  exact h (by simpa only [piece_apply,ite_true,Matrix.zero_apply] using he)

private def remaining (g : Rep b K) : Finset M :=
  (shifts b).filter fun ν =>
    ν ∈ active g ∨ ∃ δ ∈ active g, height b δ < height b ν

private theorem remaining_lt (hm : μ ∈ active g)
    (hl : ∀ ν ∈ active g, height b μ ≤ height b ν)
    (hz : piece μ (matrix h - 1) = 0)
    (he : ∀ ν, height b ν ≤ height b μ → ν ≠ μ →
      piece ν (matrix h - 1) = piece ν (matrix g - 1)) :
    (remaining h).card < (remaining g).card := by
  have ht (ν : M) (ha : ν ∈ active h) (hv : height b ν ≤ height b μ) :
      ν ∈ active g := by
    have hne : ν ≠ μ := by
      rintro rfl
      exact active_iff.mp ha hz
    exact active_iff.mpr (by rw [← he ν hv hne]; exact active_iff.mp ha)
  apply Finset.card_lt_card
  constructor
  · intro ν hν
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hν
    refine Finset.mem_filter.mpr ⟨hs,?_⟩
    rcases lt_or_ge (height b μ) (height b ν) with hlt|hle
    · exact Or.inr ⟨μ,hm,hlt⟩
    rcases ha with ha|⟨δ,hδ,hd⟩
    · exact Or.inl (ht ν ha hle)
    exact Or.inr ⟨δ,ht δ hδ (hd.le.trans hle),hd⟩
  intro hsub
  have hμ : μ ∈ remaining g :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,Or.inl hm⟩
  rcases (Finset.mem_filter.mp (hsub hμ)).2 with ha|⟨ν,hν,hlt⟩
  · exact active_iff.mp ha hz
  exact hlt.not_ge (hl ν (ht ν hν hlt.le))

theorem matrix_induction (Q : Rep b K → Prop) (one : Q 1)
    (step : ∀ (g : Rep b K) (μ : M), piece μ (matrix g - 1) ≠ 0 →
      (∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j)) →
      (∀ g' : Rep b K, piece μ (matrix g' - 1) = 0 →
        (∀ ν : M, height b ν ≤ height b μ → ν ≠ μ →
          piece ν (matrix g' - 1) = piece ν (matrix g - 1)) → Q g') → Q g)
    (g : Rep b K) : Q g := by
  generalize hn : (remaining g).card = n
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases ha : (active g).Nonempty
    · obtain ⟨μ,hm,hl⟩ := Finset.exists_min_image (active g) (height b) ha
      apply step g μ (active_iff.mp hm) (fun _ _ he => hl _ (active_entry he))
      intro g' hz he
      exact ih _ ((remaining_lt hm hl hz he).trans_eq hn) g' rfl
    have hg : g = 1 := by
      apply matrix_injective
      rw [matrix_one,← sub_eq_zero]
      ext i j
      rw [Matrix.zero_apply]
      by_contra hh
      exact ha ⟨_,active_entry hh⟩
    rwa [hg]

end GI.Geck.Bruhat
