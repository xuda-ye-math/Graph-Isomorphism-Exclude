module

public import GITheory.LogSquared.Classical.CentralChoice

@[expose] public section

/-!
# Projecting to the central character

The unnormalized character sum is already surjective onto the weight
space when the order is invertible. No splitting of the complementary
group representation is needed.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Multiplicative

variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z]
    (ρ : Multiplicative Z →* (V ≃ₗ[K] V)) (χ : Multiplicative Z →* Kˣ)

theorem weight_stable (B : V ≃ₗ[K] V) (h : ∀ z x, B (ρ z x) = ρ z (B x))
    (x : V) (hx : x ∈ weightSpace ρ χ) : B x ∈ weightSpace ρ χ := by
  intro z
  rw [← h,hx z,map_smul]

variable [Fintype Z]

noncomputable def centralSum : End K V :=
  ∑ z : Multiplicative Z, (χ z⁻¹ : K) • (ρ z).toLinearMap

theorem sum_apply (x : V) :
    centralSum ρ χ x = ∑ z : Multiplicative Z, (χ z⁻¹ : K) • ρ z x := by
  simp only [centralSum,LinearMap.sum_apply,LinearMap.smul_apply,LinearEquiv.coe_coe]

theorem sum_mem (x : V) : centralSum ρ χ x ∈ weightSpace ρ χ := by
  intro u
  rw [sum_apply,map_sum,Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro z
  change ρ u _ = (χ u : K) • (χ (u*z)⁻¹ : K) • ρ (u*z) x
  rw [map_smul,map_mul ρ,mul_apply_eq_comp,smul_smul,← Units.val_mul,← map_mul,
    mul_inv_rev,mul_comm u, mul_assoc,inv_mul_cancel,mul_one]

noncomputable def centralMap : V →ₗ[K] weightSpace ρ χ :=
  (centralSum ρ χ).codRestrict (weightSpace ρ χ) (sum_mem ρ χ)

theorem central_onto (hc : (Nat.card Z : K) ≠ 0) : Function.Surjective (centralMap ρ χ) := by
  intro x
  refine ⟨(Nat.card Z : K)⁻¹ • x.val,Subtype.ext ?_⟩
  change centralSum ρ χ _ = x.val
  have eq : centralSum ρ χ x.val = (Nat.card Z : K) • x.val := by
    have h (z : Multiplicative Z) : (χ z⁻¹ : K) • ρ z x.val = x.val := by
      rw [x.property z,smul_smul,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,
        Units.val_one,one_smul]
    rw [sum_apply]
    simp only [h,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative Z ≃ Z)]
  rw [map_smul,eq,inv_smul_smul₀ hc]

theorem central_commutes (B : V ≃ₗ[K] V) (h : ∀ z x, B (ρ z x) = ρ z (B x)) (x : V) :
    centralSum ρ χ (B x) = B (centralSum ρ χ x) := by
  rw [sum_apply,sum_apply,map_sum]
  simp only [map_smul,h]

end GI.LogSquared.Classical.Twist.Data
