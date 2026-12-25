module

public import GITheory.LogSquared.Classical.PolarDual

@[expose] public section

/-!
# A full affine family of distinct rational cells
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Module (ZMod p) W]
    [IsScalarTower (ZMod p) F W] [Finite F] [Finite W]
    (P : Plane Q) (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    (l : Dual (ZMod p) W)

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (L : Multiplicative W →* (M ≃ₗ[K] M))

omit [Finite F] [Finite W] in
theorem arrow (h : omegaGroup Q) (a : M ≃ₗ[K] M)
    (ha : ∀ v, MulAut.conj a (L (ofAdd v)) = L (ofAdd (h.val v))) :
    Nonempty (Arrow L l (l.comp ((h.val.restrictScalars (ZMod p)).toLinearMap))) := by
  refine ⟨(h.val.restrictScalars (ZMod p)).symm,a.symm,fun v => ?_,fun v x => ?_⟩
  · change l (h.val (h.val.symm v)) = _
    rw [LinearEquiv.apply_symm_apply]
  have he := ha (h.val.symm v)
  rw [LinearEquiv.apply_symm_apply,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
  apply a.injective
  change a (L (ofAdd (h.val.symm v)) (a.symm x)) = a (a.symm _)
  rw [← mul_apply_eq_comp,he,mul_apply_eq_comp,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

variable [FiniteDimensional K M]
include hq hd

theorem polar_bound (hp : (p : K) ≠ 0) (hl : l ≠ 0)
    (he : ∀ h : omegaGroup Q, ∃ a : M ≃ₗ[K] M,
      ∀ v, MulAut.conj a (L (ofAdd v)) = L (ofAdd (h.val v))) :
    Nat.card F ^ (finrank F W - 2) * finrank K (cell L l) ≤ finrank K M := by
  obtain ⟨P⟩ := plane (Levi.radical hq) (by omega)
  obtain ⟨h,hh⟩ := detect P hq hd l hl
  let _ := Fintype.ofFinite P.rest
  let _ := Module.Finite.of_finite (R := F) (M := P.rest)
  have ht := orbit L hp l _ (spread P hq hd l h hh) (fun c => by
    obtain ⟨a,ha⟩ := he (h * slide P hq hd c)
    exact arrow l L _ a ha)
  rw [← Nat.card_eq_fintype_card,natCard_eq_pow_finrank (K := F) (V := ↥P.rest)] at ht
  rwa [show finrank F W - 2 = finrank F P.rest by have := P.dimension; omega]

theorem polar_drop (hp : (p : K) ≠ 0) {v : W} {x : M} (hx : act L v x ≠ x)
    (he : ∀ h : omegaGroup Q, ∃ a : M ≃ₗ[K] M,
      ∀ u, MulAut.conj a (L (ofAdd u)) = L (ofAdd (h.val u))) :
    ∃ f : Dual (ZMod p) W, f v = 1 ∧ cell L f ≠ ⊥ ∧
      Nat.card F ^ (finrank F W - 2) * finrank K (cell L f) ≤ finrank K M := by
  let _ := Fintype.ofFinite W
  obtain ⟨f,hf,hc⟩ := exists_cell L hp hx
  have hn : f ≠ 0 := fun hz => zero_ne_one (α := ZMod p) (by rw [hz] at hf; exact hf)
  exact ⟨f,hf,hc,polar_bound hq hd f L hp hn he⟩

end GI.LogSquared.Classical.Polar
