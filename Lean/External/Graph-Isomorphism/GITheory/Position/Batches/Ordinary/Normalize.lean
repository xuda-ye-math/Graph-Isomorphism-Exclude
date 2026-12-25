module

public import GITheory.Position.Batches.Maps

@[expose] public section

/-!
# Normalizing a supplied projective action

Precompose all lifts with the inverse of the identity lift. It is a
scalar map, so the subspace action is unchanged. This works without
any tests for equality in the acting group.
-/

namespace GI.Position.Batches.Ordinary

open GI.FiniteAlgebra Module

variable {F H V : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  (ρ : ProjectiveRight F H V)

def lift (g : H) : V ≃ₗ[F] V := (ρ.act 1).symm.trans (ρ.act g)

theorem lift_one (v : V) : lift ρ 1 v = v :=
  (ρ.act 1).apply_symm_apply v

theorem lift_scale : ∃ a : Fˣ, ∀ (g : H) (x : V), lift ρ g x = (a : F) • ρ.act g x := by
  obtain ⟨a,h⟩ := ρ.act_mul 1 1
  rw [one_mul] at h
  have he (x : V) : (ρ.act 1).symm x = (a : F) • x := by
    apply (ρ.act 1).injective
    rw [LinearEquiv.apply_symm_apply,map_smul]
    obtain ⟨y,rfl⟩ := (ρ.act 1).surjective x
    exact h y
  refine ⟨a,fun g x => ?_⟩
  rw [lift,LinearEquiv.trans_apply,he,map_smul]

def normalize : ProjectiveRight F H V where
  act := lift ρ
  act_mul g h := by
    obtain ⟨c,hc⟩ := ρ.act_mul g h
    obtain ⟨a,ha⟩ := lift_scale ρ
    refine ⟨c*a⁻¹,fun v => ?_⟩
    rw [ha,ha,ha,hc,map_smul,Units.val_mul,← mul_smul,← mul_smul,
      ← mul_smul,mul_assoc (c : F) (↑a⁻¹ : F),Units.inv_mul,mul_one,mul_comm]

theorem normalize_subspaces (g : H) (U : Submodule F V) :
    (normalize ρ).subspaces.act U g = ρ.subspaces.act U g := by
  obtain ⟨a,ha⟩ := lift_scale ρ
  change U.map (lift ρ g).toLinearMap = U.map (ρ.act g).toLinearMap
  ext z
  rw [Submodule.mem_map,Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,U.smul_mem (a : F) hv,(map_smul (ρ.act g) _ _).trans (ha g v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨_,U.smul_mem (↑a⁻¹ : F) hv,?_⟩
    rw [LinearEquiv.coe_toLinearMap,ha,map_smul,← mul_smul,Units.mul_inv,one_smul]
    rfl

end GI.Position.Batches.Ordinary
