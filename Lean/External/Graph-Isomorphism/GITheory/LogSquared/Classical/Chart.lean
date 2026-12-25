module

public import GITheory.LogSquared.Classical.Transport
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# Dimension drop on a transitive family of additive directions

Use only the affine chart of forms with value one at g. There are at
least |U|/p forms in this chart. They have pairwise distinct kernels,
so this count avoids projectivizing the dual space.
-/

namespace GI.LogSquared.Classical
open Multiplicative Module

variable {p : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]

abbrev Chart (p : ℕ) [Fact p.Prime] [Module (ZMod p) U] (g : U) :=
  {f : Dual (ZMod p) U // f g = 1}

theorem distinct (g : U) : Separate (fun f : Chart p g => f.val) := by
  intro f h hne
  obtain ⟨v,hv⟩ : ∃ v, h.val v ≠ f.val v := by
    by_contra! he
    exact hne (Subtype.ext (LinearMap.ext fun v => (he v).symm))
  refine ⟨(h.val v-f.val v)⁻¹ • (v-f.val v • g),?_,?_⟩
  · simp [map_sub,map_smul,f.property]
  · simp [map_sub,map_smul,h.property,inv_mul_cancel₀ (sub_ne_zero.mpr hv)]

variable [Fintype U]

local instance : Finite (Dual (ZMod p) U) :=
  Finite.of_injective (fun f : Dual (ZMod p) U => (f : U → ZMod p))
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem chart_size {g : U} {l : Dual (ZMod p) U} (hl : l g = 1) :
    Nat.card U ≤ Nat.card (Chart p g) * p := by
  let E : Dual (ZMod p) U → Chart p g × ZMod p :=
    fun f => (⟨f+(1-f g) • l,by simp [hl]⟩, f g)
  have hinj : Function.Injective E := by
    intro f h he
    have h₁ : f+(1-f g) • l = h+(1-h g) • l := congrArg (fun x => x.1.val) he
    have h₂ : f g = h g := congrArg Prod.snd he
    rw [h₂] at h₁
    exact add_right_cancel h₁
  have h := Nat.card_le_card_of_injective E hinj
  rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := ZMod p) (V := Dual (ZMod p) U),
    Subspace.dual_finrank_eq,← Module.natCard_eq_pow_finrank,
    Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at h
  exact h

variable (ρ : Multiplicative U →* (V ≃ₗ[K] V)) [FiniteDimensional K V]

theorem rational_drop (hp : (p : K) ≠ 0) {g : U} {x : V} (hx : act ρ g x ≠ x)
    (ha : ∀ l f : Dual (ZMod p) U, l g = 1 → f g = 1 → Nonempty (Arrow ρ l f)) :
    ∃ l : Dual (ZMod p) U, l g = 1 ∧ cell ρ l ≠ ⊥ ∧
      Nat.card U * finrank K (cell ρ l) ≤ p * finrank K V := by
  classical
  obtain ⟨l,hl,hc⟩ := exists_cell ρ hp hx
  let _ := Fintype.ofFinite (Chart p g)
  have h := orbit ρ hp l (fun f : Chart p g => f.val) (distinct g)
    (fun f => ha l f.val hl f.property)
  refine ⟨l,hl,hc,(Nat.mul_le_mul_right _ (chart_size hl)).trans ?_⟩
  rw [Nat.card_eq_fintype_card,mul_comm _ p,mul_assoc]
  exact Nat.mul_le_mul_left p h

end GI.LogSquared.Classical
