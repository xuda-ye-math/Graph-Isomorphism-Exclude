module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Spectrum
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Lines

@[expose] public section

/-!
# Separating the simultaneous eigenlines

An independent family of diagonal endomorphisms of size equal to
the ambient dimension spans the full diagonal algebra. Its joint
eigenvectors are supported on single coordinates. Any projective
action normalizing the family up to scalars permutes these lines.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra

variable {F V I J G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    {T : I → End F V} {b : Basis J F V} {l : I → J → F}

private theorem independent [Fintype I] (hi : LinearIndependent F T)
    (hd : ∀ i j, T i (b j) = l i j • b j) : LinearIndependent F l := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c h
  apply hi c
  apply b.ext
  intro j
  have e := congrFun h j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  simp only [LinearMap.smul_apply, hd, smul_smul, ← Finset.sum_smul, e, zero_smul]

private theorem separate [Fintype I] [Fintype J] (hi : LinearIndependent F l)
    (hn : Fintype.card I = Fintype.card J) {j k : J} (h : ∀ i, l i j = l i k) : j = k := by
  classical
  have hsp : Submodule.span F (Set.range l) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hi, finrank_pi, hn]
  have e (u : J → F) : u j = u k := by
    have hu : u ∈ Submodule.span F (Set.range l) := by rw [hsp]; exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h i
    | zero => rfl
    | add _ _ _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]
    | smul _ _ _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha]
  by_contra hn
  have ht := e (fun x => if j = x then 1 else 0)
  simp [hn] at ht

private theorem coord (hd : ∀ i j, T i (b j) = l i j • b j) (v : V) (i : I) (j : J) :
    b.repr (T i v) j = l i j * b.repr v j := by
  classical
  have h : b.coord j ∘ₗ T i = l i j • b.coord j := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, hd, map_smul, LinearMap.smul_apply]
    by_cases hk : k = j
    · rw [hk]
    · simp [Basis.coord_apply, hk]
  exact DFunLike.congr_fun h v

private theorem eigenline [Fintype I] [Fintype J] (hi : LinearIndependent F T)
    (hn : Fintype.card I = Fintype.card J)
    (hd : ∀ i j, T i (b j) = l i j • b j) {v : V}
    (hv : v ≠ 0) (he : ∀ i, ∃ a : F, T i v = a • v) :
    ∃ (j : J) (c : Fˣ), v = (c : F) • b j := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, b.repr v j ≠ 0 := by
    by_contra! h
    exact hv (b.ext_elem fun i => by rw [h, map_zero]; rfl)
  refine ⟨j, Units.mk0 _ hj, b.ext_elem fun k => ?_⟩
  by_cases hk : k = j
  · simp [hk]
  have hz : b.repr v k = 0 := by
    by_contra hne
    apply hk
    refine separate (independent hi hd) hn fun i => ?_
    obtain ⟨a, ha⟩ := he i
    have h (m : J) (hm : b.repr v m ≠ 0) : l i m = a := by
      apply mul_right_cancel₀ hm
      rw [← coord hd, ha, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (h k hne).trans (h j hj).symm
  simp [hz, Ne.symm hk]

theorem normalized [Finite F] [FiniteDimensional F V] [Fintype I]
    (ρ : ProjectiveRight F G V) (family : I → End F V)
    (hi : LinearIndependent F family) (hn : Fintype.card I = finrank F V)
    (hc : ∀ i j, Commute (family i) (family j))
    (hp : ∀ i, family i ^ (Nat.card F - 1) = 1)
    (ha : ∀ g i, ∃ (j : I) (c : F), ∀ v, family i (ρ.act g v) = c • ρ.act g (family j v)) :
    Nonempty (LineBasis ρ) := by
  obtain ⟨J, b, l, hl⟩ := eigenbasis family hc hp
  let _ := FiniteDimensional.fintypeBasisIndex b
  refine ⟨⟨J, b, fun g j => ?_⟩⟩
  refine eigenline hi (hn.trans (finrank_eq_card_basis b)) hl
    (by simpa using b.ne_zero j) fun i => ?_
  obtain ⟨k, c, h⟩ := ha g i
  exact ⟨c * l k j, by rw [h, hl, map_smul, mul_smul]⟩

end GI.Vector.Coordinates.Isotropic
