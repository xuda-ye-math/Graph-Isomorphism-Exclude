module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Descent

@[expose] public section

/-!
# Spans of projective lifts

A product of lifts is a nonzero multiple of a lift. This gives an
exact description of the linear space under the generated algebra,
including the identity even when the identity lift is unnormalized.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra Module

variable {F T X : Type} [Field F] [Group T] [AddCommGroup X] [Module F X]
    (τ : ProjectiveRight F T X)

def lifts := Algebra.adjoin F (Set.range fun t => (τ.act t).toLinearMap)

theorem lift_mem (t : T) : (τ.act t).toLinearMap ∈ lifts τ := Algebra.subset_adjoin ⟨t,rfl⟩

theorem identity_lift :
    ∃ c : Fˣ, (τ.act 1).toLinearMap = (c : F) • (1 : End F X) := by
  obtain ⟨a,ha⟩ := (in_kernel_iff τ 1).mp τ.conjugation.left.ker.one_mem
  exact ⟨a,LinearMap.ext ha⟩

theorem product_lift (t u : T) :
    ∃ c : Fˣ, (τ.act (t*u)).toLinearMap =
      (c : F) • ((τ.act u).toLinearMap * (τ.act t).toLinearMap) := by
  obtain ⟨a,ha⟩ := τ.act_mul t u
  exact ⟨a,LinearMap.ext ha⟩

theorem lift_span :
    (lifts τ).toSubmodule = Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) := by
  let S : Submonoid (End F X) := {
    carrier := {x | ∃ t : T, ∃ c : Fˣ, x = (c : F) • (τ.act t).toLinearMap}
    one_mem' := by
      obtain ⟨a,ha⟩ := identity_lift τ
      refine ⟨1,a⁻¹,?_⟩
      rw [ha,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    mul_mem' := by
      rintro _ _ ⟨t,a,rfl⟩ ⟨u,b,rfl⟩
      obtain ⟨c,hc⟩ := product_lift τ u t
      refine ⟨u*t,a*b*c⁻¹,?_⟩
      rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel_right,Units.val_mul,mul_smul,
        Algebra.smul_mul_assoc,Algebra.mul_smul_comm] }
  apply le_antisymm
  · rw [lifts, Algebra.adjoin_eq_span]
    have hs : Submonoid.closure (Set.range fun t => (τ.act t).toLinearMap) ≤ S := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨t,rfl⟩
      exact ⟨t,1,(one_smul F _).symm⟩
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨t,c,rfl⟩ := hs hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact lift_mem τ t

theorem degree_le [Finite T]
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤) :
    finrank F X ^ 2 ≤ Nat.card T := by
  let _ := Fintype.ofFinite T
  have hh := finrank_le_of_span_eq_top hf
  rw [Nat.card_eq_fintype_card,sq]
  by_cases h : Module.Finite F X
  · rwa [finrank_linearMap] at hh
  · rw [finrank_of_not_finite h,zero_mul]
    exact Nat.zero_le _

end GI.Vector.Coordinates.ChiefSection
