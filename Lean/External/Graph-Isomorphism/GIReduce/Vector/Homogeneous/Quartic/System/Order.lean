module

public import GIReduce.Vector.Homogeneous.Quartic.System.Decision
public import GITheory.Group.Primitive.Quartic.Order

@[expose] public section

/-!
# Cost of adding a primitive block action

The full action need not be faithful, and its restriction to the
top kernel need not be primitive. We estimate the full image first
and then use subgroup monotonicity for the restricted image.
-/

namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Quartic

variable {d b : ℕ}

theorem primitive_charge (d b : ℕ) :
    Nat.clog 2 b * primitiveExponent d b ≤ 2^20 * (d + 2 + Nat.clog 2 b)^4 := by
  let m := d + 2 + Nat.clog 2 b
  have hm : 1 ≤ m := by unfold m; omega
  have hb : Nat.clog 2 b ≤ m := Nat.le_add_left _ _
  have hd : d ≤ m := by unfold m; omega
  have hq : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have he : primitiveExponent d b ≤ 9411 * m^2 := by
    unfold primitiveExponent
    have hl := Nat.log_le_clog 2 b
    have h := Nat.pow_le_pow_left hd 2
    omega
  calc
    _ ≤ m^2 * (9411 * m^2) := Nat.mul_le_mul (hb.trans hq) he
    _ = 9411 * m^4 := by ring
    _ ≤ 2^20 * m^4 := Nat.mul_le_mul_right _ (by decide)

theorem primitive_image_log {G : Type} [Group G] (ρ : RightAction G (Fin b))
    (hp : ρ.Primitive) (h : GammaHat d G) :
    Nat.clog 2 (Nat.card ρ.toPerm.range) ≤ 2^20 * (d + 2 + Nat.clog 2 b)^4 := by
  have he := Primitive.primitive_range ρ hp
  have hf : Function.Injective (Primitive.action ρ.toPerm.range).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact Subgroup.subtype_injective _
  have hg := GammaHat.of_surjective _ ρ.toPerm.rangeRestrict_surjective h
  have ho := faithful_order he hf hg.gamma (Nat.card_fin b).le
  rw [Nat.card_fin] at ho
  exact (Nat.clog_mono_right 2 ho).trans
    ((Bound.Monomial.log_power _ _).trans (primitive_charge d b))

theorem kernel_order {G : Type} [Group G] (ρ : RightAction G (Fin b))
    (K : Subgroup G) (hp : ρ.Primitive) (h : GammaHat d G) :
    Nat.clog 2 (Nat.card (ρ.toPerm.comp K.subtype).range) ≤
      2^20 * (d + 2 + Nat.clog 2 b)^4 := by
  have he : (ρ.toPerm.comp K.subtype).range ≤ ρ.toPerm.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact (Nat.clog_mono_right _ (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective he))).trans
    (primitive_image_log ρ hp h)

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {ρ : LinearRight F G V} {K : Subgroup G}

theorem Branch.order (R : Branch ρ K) (h : GammaHat d G) :
    Nat.clog 2 (Nat.card (R.system.τ.toPerm.comp K.subtype).range) ≤
      2^20 * (d + 2 + Nat.clog 2 R.b)^4 :=
  kernel_order _ _ R.primitive h

end GI.Vector.Homogeneous.Split
