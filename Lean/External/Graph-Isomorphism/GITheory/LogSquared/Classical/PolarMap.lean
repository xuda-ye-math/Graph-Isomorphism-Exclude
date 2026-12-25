module

public import GITheory.LogSquared.Classical.PolarWords
public import GITheory.LogSquared.Classical.PolarScan

@[expose] public section

/-!
# Compatibility of the operator words with linear inclusions
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.FiniteAlgebra Natural Module
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : ProjectiveRight K G M) (B : Heads Q G) (P : Plane Q) (C : Chart P)

variable {V : Type*} [AddCommGroup V] [Module K V] (σ : ProjectiveRight K G V)
    (i : V →ₗ[K] M) (hi : ∀ g x, ρ.act g (i x) = i (σ.act g x))

theorem comm_map {a b : M ≃ₗ[K] M} {c d : V ≃ₗ[K] V}
    (ha : ∀ x, a (i x) = i (c x)) (hb : ∀ x, b (i x) = i (d x)) (v : V) :
    ⁅a,b⁆ (i v) = i (⁅c,d⁆ v) := by
  have hc (x : V) : a⁻¹ (i x) = i (c⁻¹ x) := by
    apply a.injective
    rw [← mul_apply_eq_comp,mul_inv_cancel,one_apply_eq_self,ha,← mul_apply_eq_comp,
      mul_inv_cancel,one_apply_eq_self]
  have hd (x : V) : b⁻¹ (i x) = i (d⁻¹ x) := by
    apply b.injective
    rw [← mul_apply_eq_comp,mul_inv_cancel,one_apply_eq_self,hb,← mul_apply_eq_comp,
      mul_inv_cancel,one_apply_eq_self]
  simp only [commutatorElement_def,mul_apply_eq_comp,hc,hd,ha,hb]

include hi in
theorem act_map (w : W) (x : V) :
    act (operators ρ B P C) w (i x) = i (act (operators σ B P C) w x) := by
  change word ρ B P w (i x) = i (word σ B P w x)
  rw [word,word,mul_apply_eq_comp,mul_apply_eq_comp,comm_map i (hi _) (hi _),
    comm_map i (hi _) (hi _)]

include hi in
theorem project_map [Fintype W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
    (f : Dual (ZMod p) W) (e : W) (v : V) :
    project (operators ρ B P C) f e (i v) = i (project (operators σ B P C) f e v) := by
  have g : gather (operators ρ B P C) f e (i v) =
      i (gather (operators σ B P C) f e v) := by
    simp only [gather_apply,map_sum,act_map ρ B P C σ i hi]
  rw [project_apply,project_apply,g,map_sub,map_nsmul]
  simp only [avg,act_map ρ B P C σ i hi,map_sum]

end GI.LogSquared.Classical.Polar
