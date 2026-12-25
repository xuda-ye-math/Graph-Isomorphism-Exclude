module

public import GITheory.Group.Orthogonal.Isotropic

@[expose] public section

/-!
# Splitting off a hyperbolic plane

The radical is the radical of the quadratic form itself. Its polar
bilinear form may be singular in characteristic two.
-/

namespace GI.Orthogonal

open QuadraticMap
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Plane (Q : QuadraticForm F V) where
  u : V
  v : V
  left : Q u = 0
  right : Q v = 0
  dual : polar Q u v = 1

variable {Q : QuadraticForm F V}

theorem plane_of_isotropic (hQ : Q.radical = ⊥) {u : V} (hu : u ≠ 0) (hq : Q u = 0) :
    Nonempty (Plane Q) := by
  have hx : ∃ w, polar Q u w ≠ 0 := by
    by_contra! hn
    have hm : u ∈ Q.radical :=
      ⟨hq,LinearMap.ext (fun y => by rw [polarBilin_apply_apply,hn,LinearMap.zero_apply])⟩
    exact hu (hQ ▸ hm : u ∈ (⊥ : Submodule F V))
  obtain ⟨w,hw⟩ := hx
  let y := (polar Q u w)⁻¹ • w
  have hy : polar Q u y = 1 := by
    rw [show y = (polar Q u w)⁻¹ • w from rfl,polar_smul_right,smul_eq_mul,inv_mul_cancel₀ hw]
  refine ⟨u,y + (-Q y) • u,hq,?_,?_⟩
  · rw [QuadraticMap.map_add Q,QuadraticMap.map_smul Q (-Q y),polar_smul_right,polar_comm Q y,
      hy,hq,smul_zero,add_zero,smul_eq_mul,mul_one,add_neg_cancel]
  · rw [polar_add_right,hy,polar_smul_right,polar_self,hq,smul_zero,smul_zero,add_zero]

theorem plane [Finite F] [Finite V] (hQ : Q.radical = ⊥)
    (hd : 3 ≤ Module.finrank F V) : Nonempty (Plane Q) := by
  obtain ⟨u,hu,hq⟩ := isotropic Q hd
  exact plane_of_isotropic hQ hu hq

namespace Plane

variable (P : Plane Q)

noncomputable def rest : Submodule F V :=
  (Q.polarBilin P.u).ker ⊓ (Q.polarBilin P.v).ker

theorem mem_rest (z : V) : z ∈ P.rest ↔ polar Q P.u z = 0 ∧ polar Q P.v z = 0 := by
  rw [rest,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,
    polarBilin_apply_apply,polarBilin_apply_apply]

noncomputable def tail : QuadraticForm F P.rest := Q.comp P.rest.subtype

noncomputable def join : ((F × F) × P.rest) →ₗ[F] V where
  toFun x := x.1.1 • P.u + x.1.2 • P.v + x.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]
    abel
  map_smul' c x := by simp [mul_smul,smul_add]

theorem first (x : (F × F) × P.rest) : polar Q P.v (P.join x) = x.1.1 := by
  change polar Q P.v (_ + _ + _) = _
  rw [polar_add_right,polar_add_right,polar_smul_right,polar_smul_right,
    polar_comm Q P.v P.u,P.dual,polar_self,P.right,(P.mem_rest _).mp x.2.property |>.2]
  simp

theorem second (x : (F × F) × P.rest) : polar Q P.u (P.join x) = x.1.2 := by
  change polar Q P.u (_ + _ + _) = _
  rw [polar_add_right,polar_add_right,polar_smul_right,polar_smul_right,
    P.dual,polar_self,P.left,(P.mem_rest _).mp x.2.property |>.1]
  simp

theorem injective : Function.Injective P.join := by
  intro x y he
  have ha : x.1.1 = y.1.1 := by rw [← P.first,← P.first,he]
  have hb : x.1.2 = y.1.2 := by rw [← P.second,← P.second,he]
  refine Prod.ext (Prod.ext ha hb) (Subtype.ext ?_)
  change x.1.1 • P.u + x.1.2 • P.v + x.2.val = _ at he
  rw [ha,hb] at he
  exact add_left_cancel he

theorem surjective : Function.Surjective P.join := by
  intro y
  let a := polar Q P.v y
  let b := polar Q P.u y
  let z := y - (a • P.u + b • P.v)
  have hz : z ∈ P.rest := by
    rw [P.mem_rest]
    simp only [z,polar_sub_right,polar_add_right,polar_smul_right,polar_self,P.left,
      P.right,P.dual,polar_comm Q P.v P.u,smul_zero,mul_zero,zero_add,add_zero,smul_eq_mul,
      mul_one,a,b,sub_self,and_self]
  exact ⟨((a,b),⟨z,hz⟩),add_sub_cancel _ _⟩

noncomputable def coords : ((F × F) × P.rest) ≃ₗ[F] V :=
  LinearEquiv.ofBijective _ ⟨P.injective,P.surjective⟩

theorem value (x : (F × F) × P.rest) :
    Q (P.coords x) = x.1.1 * x.1.2 + P.tail x.2 := by
  change Q (x.1.1 • P.u + x.1.2 • P.v + x.2.val) = _ + Q x.2.val
  obtain ⟨hu,hv⟩ := (P.mem_rest _).mp x.2.property
  rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q]
  simp [QuadraticMap.map_smul,polar_add_left,polar_smul_left,polar_smul_right,
    P.left,P.right,P.dual,hu,hv,mul_comm]

end Plane
end GI.Orthogonal
