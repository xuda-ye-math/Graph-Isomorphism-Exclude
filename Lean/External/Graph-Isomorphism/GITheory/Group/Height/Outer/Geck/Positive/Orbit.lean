module

public import GITheory.Group.Height.Outer.Geck.Positive.Root

@[expose] public section

/-!
# Recognizing simple directions by Weyl orbit signs

At a point of minimal positive height a reflection in a positively
paired simple root must reverse the sign. Such a weight lies on the
corresponding simple ray, by nonnegativity of its coordinates.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {μ ν : M}

/-- A summand in the positive cone of a simple multiple is on the same ray. -/
theorem simple_ray (i : b.support) (hμ : μ ∈ rootCone b) (hν : ν ∈ rootCone b)
    {z : ℤ} (hs : μ + ν = z • P.root i) (h : μ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ μ = n • P.root i := by
  classical
  have he : μ = coord b μ i • P.root i := by
    refine coord_ext (b := b) (cone_span hμ)
      (Submodule.smul_mem _ _ (root_span P i)) fun j => ?_
    rw [coord_zsmul b (root_span P i), coord_simple, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp [hij]
    · have hc := congrArg (fun x => coord b x j) hs
      simp only [coord_add b (cone_span hμ) (cone_span hν), Finsupp.add_apply,
        coord_zsmul b (root_span P i), coord_simple, Finsupp.smul_apply,
        Finsupp.single_apply, ite_eq_right hij, smul_zero] at hc
      rw [ite_eq_right hij, mul_zero]
      have := coord_nonneg hμ j
      have := coord_nonneg hν j
      omega
  have hp : 0 < coord b μ i := (coord_nonneg hμ i).lt_of_ne fun h0 => h (by
    rw [he, ← h0, zero_smul])
  refine ⟨(coord b μ i).toNat, by omega, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hp.le]
  exact he

theorem reflect_weight (P : RootPairing ι ℤ M N) (i : ι) (μ : M) :
    weylGroup.ofIdx P i • μ = μ - P.coroot' i μ • P.root i := by
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply]

theorem height_reflect (i : b.support) (hμ : μ ∈ P.rootSpan ℤ) :
    height b (weylGroup.ofIdx P i • μ) = height b μ - P.coroot' i μ := by
  rw [reflect_weight, height_sub b hμ (Submodule.smul_mem _ _ (root_span P i)),
    height_zsmul b (root_span P i), height_simple i, mul_one]

/-- If a nonzero positive weight has no Weyl translate of mixed sign,
then it has a Weyl translate in a simple-root direction. -/
theorem to_simple [Finite ι] (h : μ ≠ 0) (hμ : μ ∈ rootCone b)
    (hs : ∀ w : P.weylGroup, w • μ ∈ rootCone b ∨ -(w • μ) ∈ rootCone b) :
    ∃ w : P.weylGroup, ∃ i : b.support, ∃ n : ℕ, 0 < n ∧ w • μ = n • P.root i := by
  classical
  have hmin : ∃ t : ℕ, ∃ w : P.weylGroup,
      w • μ ∈ rootCone b ∧ (height b (w • μ)).toNat = t :=
    ⟨_, 1, by simpa using hμ, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec hmin
  have hne : w • μ ≠ 0 := fun heq => h (by
    simpa using congrArg (fun x : M => w⁻¹ • x) heq)
  obtain ⟨i, hi⟩ := weight_nonzero hne hw
  have hn := hs (weylGroup.ofIdx P i * w)
  rw [mul_smul] at hn
  have hn' := hn.resolve_left fun hp => by
    have hl : Nat.find hmin ≤ (height b (weylGroup.ofIdx P i • w • μ)).toNat :=
      Nat.find_min' hmin ⟨weylGroup.ofIdx P i * w, by rwa [mul_smul], by rw [mul_smul]⟩
    rw [height_reflect i (cone_span hw)] at hl
    have := height_pos hw hne
    omega
  refine ⟨w, i, simple_ray i hw hn' (z := P.coroot' i (w • μ)) ?_ hne⟩
  rw [reflect_weight, ← sub_eq_add_neg, sub_sub_cancel]

end GI.Geck.Bruhat
