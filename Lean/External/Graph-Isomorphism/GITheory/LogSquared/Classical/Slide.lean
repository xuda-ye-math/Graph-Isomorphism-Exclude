module

public import GITheory.LogSquared.Classical.PolarSpan
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Irreducible
public import GITheory.Group.Height.Outer.Orthogonal.Translations

@[expose] public section

/-!
# Isometries at either end of a hyperbolic plane
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
open GI.Height.OuterBudget.Quad
variable [Finite F] [Finite W] (P : Plane Q) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W)

omit [Finite F] in
include hq hd in
theorem tail_regular : Regular P.tail := by
  have := P.dimension
  exact ⟨Levi.tail_nondeg P hq,by omega,Or.inr (by omega),by omega⟩

noncomputable def slide (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
    (c : P.rest) : omegaGroup Q := by
  let j := (transport P.coords).toMonoidHom
  have le : (group (form P.tail)).map j ≤ group Q := by
    rintro _ ⟨a,ha,rfl⟩
    exact Levi.transport_mem P ha
  refine ⟨j (shear P.tail c 1),?_⟩
  have lm : (Omega P.tail).map j ≤ omegaGroup Q := by
    unfold Omega
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono le le
  exact lm ⟨_,shift_mem (tail_regular P hq hd) c,rfl⟩

theorem slide_apply (c : P.rest) (w : W) :
    (slide P hq hd c).val w = w + polar Q P.u w • c.val +
      (-(polar Q w c.val + polar Q P.u w * Q c.val)) • P.u := by
  obtain ⟨x,rfl⟩ := P.coords.surjective w
  change P.coords (shear P.tail c 1 (P.coords.symm (P.coords x))) = _
  have hs : polar Q P.u (P.coords x) = x.1.2 := P.second _
  have hc : polar Q (P.coords x) c.val = polar P.tail x.2 c := by
    obtain ⟨hu,hv⟩ := (P.mem_rest _).mp c.property
    change polar Q (x.1.1 • P.u + x.1.2 • P.v + x.2.val) c.val = _
    rw [polar_add_left,polar_add_left,polar_smul_left,polar_smul_left,hu,hv,
      smul_zero,smul_zero,zero_add,zero_add]
    rfl
  rw [P.coords.symm_apply_apply,hs,hc,shear_apply]
  change P.join (move P.tail c 1 x) = P.join x + x.1.2 • c.val +
    (-(polar P.tail x.2 c + x.1.2 * P.tail c)) • P.u
  simp only [Plane.join,LinearMap.coe_mk,AddHom.coe_mk,move,one_pow,mul_one,one_mul,
    Submodule.coe_add,Submodule.coe_smul,sub_smul,neg_smul,add_smul]
  abel

end GI.LogSquared.Classical.Polar
