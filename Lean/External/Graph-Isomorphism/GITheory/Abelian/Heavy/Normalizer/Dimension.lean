module

public import GITheory.Abelian.Heavy.Normalizer.Alternative
public import GITheory.Group.Linear.Solvable

@[expose] public section

/-!
# Dimension budgets and two unconditional cases

The integer charge m times the ceiling binary logarithm of the
field size covers every vector space of dimension m. Solvable
irreducible groups and groups of bounded dimension have direct
estimates independent of any assertion about simple groups.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup
open scoped GI.Linear

variable {K F V : Type} [Group K] [Finite K] [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ}

theorem card_dimension (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] : Nat.card V ≤ 2^(Module.finrank F V * Nat.clog 2 (Nat.card F)) := by
  rw [mul_comm,pow_mul,Module.natCard_eq_pow_finrank (K := F) (V := V)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

theorem card_prime (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V ≤ 2^(Module.finrank (ZMod p) V * Nat.clog 2 p) := by
  simpa only [Nat.card_zmod] using card_dimension (ZMod p) V

theorem bounds_prime {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : K →* (V ≃ₗ[ZMod p] V)} (bound : Simple.OuterOrder.{0} c)
    (hf : Function.Injective ρ) (hi : Irreducible ρ) :
    Bounds K (Nat.card V) ((290+4*c)*(Module.finrank (ZMod p) V * Nat.clog 2 p)) :=
  bounds bound hf hi (card_prime p V)

theorem bounds_of_order {D b : ℕ} (ho : Nat.card K ≤ 2^b) : Bounds K D b := by
  have hm (U : Subgroup K) [U.Normal] : mass (K ⧸ U) ≤ b :=
    (mass.image _ (QuotientGroup.mk'_surjective U)).trans
      ((mass.le_log K).trans ((Nat.log_mono_right ho).trans (Nat.log_pow (by decide) _).le))
  exact ⟨fun _ _ _ => hm _,fun _ _ _ => hm _,(abelianOrder.le K).trans ho⟩

theorem solvable_bounds [Group.IsSolvable K] (hf : Function.Injective σ)
    (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w) : Bounds K (Nat.card V) (13*w) := by
  have : Group.IsSolvable σ.range := Group.isSolvable_of_surjective σ.rangeRestrict_surjective
  have he := Linear.solvable_irreducible V σ.range hi.range
  rw [abelianOrder.of_solvable] at he
  apply bounds_of_order
  rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv,mul_comm,pow_mul]
  exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans he).trans
    (Nat.pow_le_pow_left hw _)

set_option linter.unusedSectionVars false in
theorem dimension_bounds (hf : Function.Injective σ) (hw : Nat.card V ≤ 2^w)
    (hd : Module.finrank F V ≤ c) : Bounds K (Nat.card V) (c*w) := by
  have : Finite (Module.End F V) := Finite.of_injective
    (fun f : Module.End F V => (f : V → V)) (fun _ _ he => LinearMap.ext (congrFun he))
  have hu := (Nat.card_le_card_of_injective _ hf).trans
    (Nat.card_le_card_of_injective _ (LinearEquiv.toLinearMap_injective (R := F)
      (M := V) (M₂ := V) (σ := RingHom.id F)))
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Module.End F V),
    Module.finrank_linearMap,pow_mul,← Module.natCard_eq_pow_finrank] at hu
  apply bounds_of_order
  rw [mul_comm,pow_mul]
  exact hu.trans ((Nat.pow_le_pow_right Nat.card_pos hd).trans (Nat.pow_le_pow_left hw _))

end GI.Abelian.Heavy.Normalizer
