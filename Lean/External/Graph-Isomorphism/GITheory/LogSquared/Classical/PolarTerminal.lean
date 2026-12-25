module

public import GITheory.LogSquared.Classical.PolarOrbit
public import GITheory.LogSquared.Classical.PolarStop

@[expose] public section

/-!
# Terminal cases for the line orbit
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut
open GI.FiniteAlgebra Natural Module Twist.Data
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]

open Submodule
variable (ρ : ProjectiveRight K (omegaGroup Q) M)

def Short (q : ℕ) (σ : ProjectiveRight K G M) : Prop :=
  ∃ x : M, x ≠ 0 ∧ Covered (σ.subspaces.act (K ∙ x)) ((finrank K M)^17 * q^361)

variable [Nontrivial M]

omit [FiniteDimensional K M] [Nontrivial M] [Finite F] [Finite W] in
theorem fixed_line (x : M) (k : scalars ρ (MonoidHom.id _)) :
    ρ.subspaces.act (K ∙ x) k.val = K ∙ x := by
  obtain ⟨a,ha⟩ := (k⁻¹).property
  change (K ∙ x).map (ρ.act k.val).toLinearMap = _
  rw [Submodule.map_span,Set.image_singleton]
  have he : ρ.act k.val x = (a : K) • x := by
    have hb := ha x
    change ρ.act (k.val⁻¹)⁻¹ x = _ at hb
    rw [inv_inv] at hb
    exact hb
  exact (congrArg (fun v => K ∙ v) he).trans (span_singleton_smul_eq a.isUnit x)

set_option exponentiation.threshold 400

theorem small_stop (hd : finrank F W ≤ 19) : Short (Nat.card F) ρ := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  let _ := Fintype.ofFinite (omegaGroup Q)
  refine ⟨x,hx,(Covered.all _).mono ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective (into Q) into_inj).trans
    ((small_order Q (m := 19) hd).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos finrank_pos)))

theorem inactive (hq : Q.polarBilin.Nondegenerate)
    (he : Erases (scalars ρ (MonoidHom.id _))) : Short (Nat.card F) ρ := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  let N := scalars ρ (MonoidHom.id _)
  have h := coset_cover ρ N.subtype (x := x)
    (Covered.singleton (K ∙ x) (fixed_line ρ x))
  rw [Subgroup.range_subtype,mul_one] at h
  refine ⟨x,hx,h.mono ((erased hq he).trans ?_)⟩
  exact (Nat.pow_le_pow_right Nat.card_pos (by decide : 36 ≤ 361)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos finrank_pos))

end GI.LogSquared.Classical.Polar
