module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split.Orientation
public import GITheory.Group.Orthogonal.Coordinates

@[expose] public section

/-!
# The derived group preserves the matrix triple product

Left multiplication by a determinant-one matrix preserves the product
x adj(y) z. Normalizing an arbitrary determinant isometry at the identity
therefore shows that the isometry preserves this product or reverses its
outer arguments. The commutator subgroup preserves it.
-/

namespace GI.Height.OuterBudget.Quad.Split

open GI.Orthogonal Matrix
open scoped commutatorElement

abbrev isometries (F : Type*) [Field F] : Subgroup (M F ≃ₗ[F] M F) :=
  group (fun x : M F => x.det)

abbrev derived (F : Type*) [Field F] : Subgroup (M F ≃ₗ[F] M F) :=
  ⁅isometries F,isometries F⁆

variable {F : Type*} [Field F]

def triple (x y z : M F) : M F := x * y.adjugate * z

def asUnit (a : M F) (ha : a.det = 1) : (M F)ˣ :=
  ⟨a,a.adjugate,by rw [mul_adjugate,ha,one_smul],by rw [adjugate_mul,ha,one_smul]⟩

theorem triple_left (a : M F) (ha : a.det = 1) (x y z : M F) :
    triple (a*x) (a*y) (a*z) = a * triple x y z := by
  rw [triple,triple,adjugate_mul_distrib,Matrix.mul_assoc a x,Matrix.mul_assoc a,
    Matrix.mul_assoc x,Matrix.mul_assoc y.adjugate,← Matrix.mul_assoc a.adjugate,
    adjugate_mul,ha,one_smul,one_mul,Matrix.mul_assoc]

theorem alternatives (g : M F ≃ₗ[F] M F) (hg : g ∈ isometries F) :
    (∀ x y z, g (triple x y z) = triple (g x) (g y) (g z)) ∨
    (∀ x y z, g (triple x y z) = triple (g z) (g y) (g x)) := by
  have hd : ∀ x, (g x).det = x.det := (mem_group _ _).mp hg
  have ha : (g 1).det = 1 := (hd _).trans det_one
  let a := asUnit (g 1) ha
  let f := g.trans (Units.mulLeftLinearEquiv F (M F) a⁻¹)
  have hf (x : M F) : (f x).det = x.det := by
    change ((g 1).adjugate * g x).det = _
    rw [det_mul,det_adjugate,ha,one_pow,one_mul,hd]
  have hf₁ : f 1 = 1 := by
    change (g 1).adjugate * g 1 = 1
    rw [adjugate_mul,ha,one_smul]
  have he (x : M F) : g x = g 1 * f x := by
    change _ = g 1 * ((g 1).adjugate * g x)
    rw [← Matrix.mul_assoc,mul_adjugate,ha,one_smul,one_mul]
  rcases orientation f hf hf₁ with h|h
  · left
    intro x y z
    rw [he (triple x y z),he x,he y,he z,triple_left _ ha,triple,triple,h,h,map_adjugate f hf hf₁]
  right
  intro x y z
  rw [he (triple x y z),he x,he y,he z,triple_left _ ha,triple,triple,h,h,
    map_adjugate f hf hf₁,Matrix.mul_assoc]

def stabilizer (F : Type*) [Field F] : Subgroup (M F ≃ₗ[F] M F) where
  carrier := {g | ∀ x y z, g (triple x y z) = triple (g x) (g y) (g z)}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y z
    rw [mul_apply_eq_comp,hh,hg]
    rfl
  inv_mem' := by
    intro g hg x y z
    change g.symm (triple x y z) = triple (g.symm x) (g.symm y) (g.symm z)
    apply g.injective
    rw [g.apply_symm_apply,hg,g.apply_symm_apply,g.apply_symm_apply,g.apply_symm_apply]

theorem derived_le : derived F ≤ stabilizer F := by
  apply Subgroup.commutator_le.mpr
  intro g hg h hh x y z
  have hc (v : M F) : ⁅g,h⁆ ((h*g) v) = (g*h) v := by
    rw [← mul_apply_eq_comp,commutatorElement_def,mul_assoc (g*h) g⁻¹ h⁻¹,
      ← _root_.mul_inv_rev,inv_mul_cancel_right]
  obtain ⟨x,rfl⟩ := (h*g).surjective x
  obtain ⟨y,rfl⟩ := (h*g).surjective y
  obtain ⟨z,rfl⟩ := (h*g).surjective z
  rw [hc,hc,hc]
  rcases alternatives g hg with h₁|h₁ <;> rcases alternatives h hh with h₂|h₂ <;>
    simp only [mul_apply_eq_comp,← h₁,← h₂] <;> exact hc _

theorem derived_product (g : derived F) (x y : M F) :
    g.val (x*y) = g.val x * (g.val 1).adjugate * g.val y := by
  have h := derived_le g.property x 1 y
  rwa [triple,adjugate_one,mul_one,triple] at h

end GI.Height.OuterBudget.Quad.Split
