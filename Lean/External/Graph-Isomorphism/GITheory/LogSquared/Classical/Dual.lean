module

public import GITheory.LogSquared.Classical.Split

@[expose] public section

/-!
# Contragredient lines over the original field

The inverse appears inside each covector. A lift at the inverse
element may differ from the actual inverse by a scalar. This
difference vanishes when testing membership in the annihilator.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Module

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] (Q : ProjectiveRight K J V) (π : G →* J)

def dualAction : ProjectiveRight K J (Dual K V) where
  act g := (Q.act g).symm.dualMap
  act_mul g h := by
    obtain ⟨a,ha⟩ := Q.act_mul g h
    refine ⟨a⁻¹,fun f => ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (Q.act (g*h)).surjective x
    simp only [LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply,
      LinearMap.smul_apply]
    rw [ha,map_smul,map_smul,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
      map_smul,Units.val_inv_eq_inv_val,inv_smul_smul₀ a.ne_zero]

theorem dual_apply (j : J) (f : Dual K V) (x : V) :
    (dualAction Q).act j f x = f ((Q.act j).symm x) := rfl

theorem dual_irreducible [FiniteDimensional K V] (hi : InnerIrreducible Q π) :
    InnerIrreducible (dualAction Q) π := by
  intro U hU
  have ht : ∀ g : G, ∀ x ∈ U.dualCoannihilator, Q.act (π g) x ∈ U.dualCoannihilator := by
    intro g x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro f hf
    obtain ⟨a,ha⟩ := Q.act_mul (π g) (π g)⁻¹
    obtain ⟨c,hc⟩ := unit_factor Q
    have he := ha x
    rw [mul_inv_cancel,hc] at he
    have hz := hx _ (hU g⁻¹ f hf)
    rw [map_inv,dual_apply] at hz
    have h := congrArg (fun z => f ((Q.act (π g)⁻¹).symm z)) he
    rw [map_smul,map_smul,map_smul,map_smul,hz,smul_zero,
      LinearEquiv.symm_apply_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left a.ne_zero
  have he : U.dualCoannihilator.dualAnnihilator = U :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases hi _ ht with h|h
  · right; rw [← he,h]; simp
  · left; rw [← he,h]; simp

end GI.LogSquared.Classical.Natural
