module

public import GITheory.LogSquared.Classical.Absolute
public import GITheory.LogSquared.Classical.Pullback

@[expose] public section

/-!
# Scalar kernels on a simple quotient
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.FiniteAlgebra Natural Module Twist.Data
variable {J K M T : Type*} [Group J] [Field K] [AddCommGroup M] [Module K M]
    [Group T] (ρ : ProjectiveRight K J M) (μ : T →* J)

def scalars : Subgroup T where
  carrier := {t | Align ρ μ t 1}
  one_mem' := (Natural.pullback ρ μ).one_mem
  mul_mem' := by
    intro x y hx hy
    change Align ρ μ (x*y) 1
    simpa only [one_mul] using aligned_mul ρ μ (g := x) (h := y) (A := 1) (B := 1) hx hy
  inv_mem' := by
    intro x hx
    change Align ρ μ x⁻¹ 1
    simpa only [inv_one] using aligned_inv ρ μ (g := x) (A := 1) hx

instance scalars_normal : (scalars ρ μ).Normal where
  conj_mem x hx y := by
    obtain ⟨a,ha⟩ := onto ρ μ y
    change Align ρ μ (y*x*y⁻¹) 1
    have he : Align ρ μ y a.val.2 := ha ▸ (show Align ρ μ (forget ρ μ a) a.val.2 from a.property)
    have hm := aligned_mul ρ μ (aligned_mul ρ μ he (show Align ρ μ x 1 from hx))
      (aligned_inv ρ μ he)
    simpa only [mul_one,mul_inv_cancel] using hm

theorem scalar_trivial [FiniteDimensional K M] [IsSimpleGroup T]
    (hi : InnerIrreducible ρ μ) (hd : 2 ≤ finrank K M) :
    scalars ρ μ = ⊥ := by
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (scalars ρ μ)).resolve_right
  intro ht
  have : Nontrivial M := finrank_pos_iff.mp (show 0 < finrank K M by omega)
  have hir : GI.Linear.Irreducible (1 : T →* (M ≃ₗ[K] M)) := by
    refine ⟨inferInstance,fun S _ => hi S ?_⟩
    intro t x hx
    have h : Align ρ μ t⁻¹ 1 :=
      show t⁻¹ ∈ scalars ρ μ from ht.symm ▸ Subgroup.mem_top _
    obtain ⟨c,hc⟩ := h
    rw [map_inv,inv_inv] at hc
    rw [hc]
    exact S.smul_mem _ hx
  exact not_trivial hir hd rfl

end GI.LogSquared.Classical.Polar
