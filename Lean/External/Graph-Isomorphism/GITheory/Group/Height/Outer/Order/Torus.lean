module

public import GITheory.Group.Height.Outer.Order.Complement
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

/-!
# Moving the torus into the complementary block

When the complement contains a hyperbolic plane, a conjugate of each
torus element fixes both original axes. Consequently the complementary
block alone maps onto every abelian quotient of the full isometry group.
-/

namespace GI.Height.OuterBudget.Quad.Full

open GI.Orthogonal QuadraticMap

variable {F Z A : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z} [CommGroup A] (p : group (form R) →* A)

theorem omega_kernel (g : Omega R) : p (includeOmega R g) = 1 := by
  apply Group.Abelianization.commutator_le_ker p
  have h : g.val ∈ (commutator (group (form R))).map (group (form R)).subtype := by
    rw [Subgroup.map_subtype_commutator]
    exact g.property
  obtain ⟨w,hw,he⟩ := h
  exact (show w = includeOmega R g from Subtype.ext he) ▸ hw

variable [Finite F] [Finite Z] (hr : Regular R) (hn : 3 ≤ Module.finrank F Z)
include hr hn

theorem torus_range (t : Fˣ) : p (torus R t) ∈ (p.comp (tailMap R)).range := by
  obtain ⟨P⟩ := plane hr.radical hn
  obtain ⟨a,c,d,hc,hd,hl,hr'⟩ := pair_transitive hr ((0,0),P.u) ((0,0),P.v)
    (by simp [form,P.left]) (by simp [form,P.right]) (by simp [modelQ_polar,P.dual])
  let w := includeOmega R a
  let s := torus R t
  have fix (x : Model F Z) (z : Z) (r : F) (hr : r ≠ 0) (he : ((0,0),z) = r • a.val x) :
      (w⁻¹ * s * w).val x = x := by
    change a.val.symm (scale Z t (a.val x)) = x
    apply a.val.injective
    rw [a.val.apply_symm_apply]
    have h : a.val x = r⁻¹ • ((0,0),z) := by rw [he,inv_smul_smul₀ hr]
    rw [h,map_smul]
    simp [scale_apply]
  obtain ⟨b,hb⟩ := fixed_block (w⁻¹ * s * w) (fix _ _ _ hc hl) (fix _ _ _ hd hr')
  refine ⟨b,?_⟩
  change p (tailMap R b) = p s
  rw [hb,map_mul,map_mul,map_inv,mul_comm (p w)⁻¹,inv_mul_cancel_right]

theorem tail_surjective (hp : Function.Surjective p) :
    Function.Surjective (p.comp (tailMap R)) := by
  intro y
  obtain ⟨g,rfl⟩ := hp y
  obtain ⟨a,t,b,rfl⟩ := decompose hr g
  rw [map_mul,map_mul,omega_kernel,one_mul]
  exact (p.comp (tailMap R)).range.mul_mem (torus_range p hr hn t) ⟨b,rfl⟩

end GI.Height.OuterBudget.Quad.Full
