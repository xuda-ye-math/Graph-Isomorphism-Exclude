module

public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# One cyclic span detects simplicity for a field of operators

In a finite domain of operators, evaluation at every nonzero vector is
injective. If one such map is onto, all are onto by dimension. Every
invariant subspace containing a nonzero vector then contains the module.
-/

namespace GI.FiniteAlgebra

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

namespace Solvable

variable (B : Subalgebra F (End F V))

def evaluate (v : V) : B →ₗ[F] V := (LinearMap.applyₗ v).comp B.val.toLinearMap

variable [Finite B] [IsDomain B]

theorem operator_injective (b : B) (hb : b ≠ 0) : Function.Injective b.val := by
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective
    (mul_left_injective₀ hb) 1
  have he (v : V) : a.val (b.val v) = v := congrArg (fun T : B => T.val v) ha
  exact Function.LeftInverse.injective he

theorem evaluate_injective {v : V} (hv : v ≠ 0) : Function.Injective (evaluate B v) := by
  intro b c he
  by_contra hn
  exact hv (operator_injective B (b-c) (sub_ne_zero.mpr hn)
    ((sub_eq_zero.mpr he).trans (map_zero _).symm))

theorem dimension_le [FiniteDimensional F V] [Nontrivial V] : finrank F B ≤ finrank F V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact LinearMap.finrank_le_finrank_of_injective (evaluate_injective B hv)

end Solvable

namespace LinearRight

variable (ρ : LinearRight F G V)

theorem invariant_operators (U : Submodule F V) (hu : ∀ g, U.map (ρ.act g) ≤ U)
    (T : End F V) (ht : T ∈ ρ.operators) : U.map T ≤ U := by
  change T ∈ Algebra.adjoin F (Set.range ρ.act) at ht
  induction ht using Algebra.adjoin_induction with
  | mem T h => obtain ⟨g,rfl⟩ := h; exact hu g
  | algebraMap r =>
    rintro _ ⟨x,hx,rfl⟩
    exact U.smul_mem r hx
  | add T S _ _ ih jh =>
    rintro _ ⟨x,hx,rfl⟩
    exact U.add_mem (ih ⟨x,hx,rfl⟩) (jh ⟨x,hx,rfl⟩)
  | mul T S _ _ ih jh =>
    rintro _ ⟨x,hx,rfl⟩
    exact ih ⟨_,jh ⟨x,hx,rfl⟩,rfl⟩

theorem cyclic_stable (v : V) : ρ.Stable (ρ.evaluate v).range := by
  have h (g : G) : ρ.subspaces.act (ρ.evaluate v).range g ≤ (ρ.evaluate v).range := by
    rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨⟨ρ.act g,ρ.act_mem g⟩ * b,rfl⟩
  intro g
  apply le_antisymm (h g)
  have hh : ρ.subspaces.act (ρ.subspaces.act (ρ.evaluate v).range g⁻¹) g ≤
      ρ.subspaces.act (ρ.evaluate v).range g := Submodule.map_mono (h g⁻¹)
  rwa [RightAction.inv_act] at hh

theorem cyclic_simple [Finite V] [Finite ρ.operators] [IsDomain ρ.operators]
    (v : V) (he : (ρ.evaluate v).range = ⊤) : ρ.Simple := by
  have hd : finrank F V ≤ finrank F ρ.operators :=
    LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp he)
  intro U hu
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hm : (ρ.evaluate x).range ≤ U := by
    rintro _ ⟨T,rfl⟩
    exact ρ.invariant_operators U hu _ T.property ⟨x,hx,rfl⟩
  apply top_unique
  apply le_trans _ hm
  apply le_of_eq
  symm
  apply Submodule.eq_top_of_finrank_eq
  have hi : Function.Injective (ρ.evaluate x) := Solvable.evaluate_injective ρ.operators hne
  rw [LinearMap.finrank_range_of_inj hi]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hd

end LinearRight
end GI.FiniteAlgebra
