module

public import GITheory.LogSquared.Classical.PolarOpposite

@[expose] public section

/-!
# Moving singular vectors by elementary isometries
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

def Erases (N : Subgroup (omegaGroup Q)) : Prop :=
  ∀ (P : Plane Q) (c : P.rest) (g : omegaGroup Q), IsRow Q P.u c.val g → g ∈ N

def Takes (N : Subgroup (omegaGroup Q)) (x y : W) : Prop :=
  ∃ g ∈ N, g.val x = y
variable {N : Subgroup (omegaGroup Q)} {x y z : W}

theorem Takes.trans (a : Takes N x y) (b : Takes N y z) : Takes N x z := by
  obtain ⟨g,hg,h⟩ := a
  obtain ⟨k,hk,e⟩ := b
  exact ⟨k*g,N.mul_mem hk hg,(congrArg k.val h).trans e⟩

theorem Takes.symm (a : Takes N x y) : Takes N y x := by
  obtain ⟨g,hg,rfl⟩ := a
  exact ⟨g⁻¹,N.inv_mem hg,g.val.symm_apply_apply x⟩

theorem intermediate (P D : Plane Q) (hp : polar Q P.u D.u = 0) :
    ∃ w, Q w = 0 ∧ polar Q P.u w ≠ 0 ∧ polar Q D.u w ≠ 0 := by
  obtain ⟨v,hv,ht⟩ : ∃ v, polar Q P.u v ≠ 0 ∧ polar Q D.u v ≠ 0 := by
    by_cases he : polar Q D.u P.v = 0
    · by_cases hf : polar Q P.u D.v = 0
      · exact ⟨P.v+D.v,by simp [polar_add_right,hf,P.dual],by simp [polar_add_right,he,D.dual]⟩
      exact ⟨D.v,hf,D.dual.trans_ne one_ne_zero⟩
    exact ⟨P.v,P.dual.trans_ne one_ne_zero,he⟩
  refine ⟨v + (-Q v / polar Q P.u v) • P.u,?_,?_,?_⟩
  · rw [QuadraticMap.map_add Q,QuadraticMap.map_smul Q,polar_smul_right,
      polar_comm Q v P.u,P.left,smul_zero,add_zero,smul_eq_mul,div_mul_cancel₀ _ hv,add_neg_cancel]
  · simpa only [polar_add_right,polar_smul_right,polar_self,P.left,smul_zero,add_zero] using hv
  rw [polar_add_right,polar_smul_right,polar_comm Q D.u P.u,hp,smul_zero,add_zero]
  exact ht

variable [Finite F] [Finite W] (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W) (hn : Erases N)
include hq hd hn

theorem reach (hx : Q x = 0) (hy : Q y = 0) (hp : polar Q x y ≠ 0) :
    Takes N x y := by
  let b := polar Q x y
  let P : Plane Q := ⟨x,b⁻¹ • y,hx,by rw [QuadraticMap.map_smul Q,hy,smul_zero],
    by rw [polar_smul_right,smul_eq_mul]; exact inv_mul_cancel₀ hp⟩
  obtain ⟨g,k,D,c,v,hg,hk,he⟩ := opposite P hq hd hp
  have hh : b • P.v = y := smul_inv_smul₀ hp y
  exact ⟨k⁻¹*g,N.mul_mem (N.inv_mem (hn P v k hk)) (hn D c g hg),
    (congrArg k.val.symm he).trans ((k.val.symm_apply_apply _).trans hh)⟩

theorem head_transitive (P D : Plane Q) : Takes N P.u D.u := by
  by_cases he : polar Q P.u D.u = 0
  · obtain ⟨w,hw,hu,hv⟩ := intermediate P D he
    exact (reach hq hd hn P.left hw hu).trans (reach hq hd hn D.left hw hv).symm
  exact reach hq hd hn P.left D.left he

end GI.LogSquared.Classical.Polar
