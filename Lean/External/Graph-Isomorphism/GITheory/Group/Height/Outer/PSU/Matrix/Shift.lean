module

public import GITheory.Group.Height.Outer.PSU.Basic
public import GITheory.Group.Height.Outer.PSU.Matrix.Plane

@[expose] public section

/-!
# Heisenberg translations in the special unitary group

Two elementary shears give a determinant-one transformation. The trace
condition on the last coordinate is precisely the cancellation needed
for the Hermitian form.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

def middleForm (x : ι → F) : (ι → F) →ₗ[F] F where
  toFun := B x
  map_add' := B_add x
  map_smul' c y := B_smul x y c

def shear (x : ι → F) (z : F) : V ι F ≃ₗ[F] V ι F :=
  Plane.column x z * Plane.row (middleForm x)

theorem shear_apply (x : ι → F) (z : F) (v : V ι F) :
    shear x z v = (v.1,v.2.1 + v.1 • x,v.2.2 + z*v.1 - B x v.2.1) := by
  rw [shear,mul_apply_eq_comp,Plane.row_apply,Plane.column_apply]
  change (v.1,v.2.1 + v.1 • x,v.2.2 - B x v.2.1 + z*v.1) = _
  rw [sub_add_eq_add_sub]

theorem Admissible.diagonal {x : ι → F} {z : F} (h : Admissible x z) :
    B x x = -(z + star z) := by rw [h,neg_neg]

theorem shear_preserve (x : ι → F) (z : F) (h : Admissible x z) (v w : V ι F) :
    form (shear x z v) (shear x z w) = form v w := by
  rw [shear_apply,shear_apply]
  simp only [form,star_sub,star_add,star_mul,star_B,add_B,B_add,smul_B,B_smul,h.diagonal]
  ring

def shift (x : ι → F) (z : F) (h : Admissible x z) : SU ι F :=
  ⟨shear x z,(mem_SU _).mpr ⟨shear_preserve x z h,by
    rw [shear,map_mul,Plane.row_det,Plane.column_det,one_mul]⟩⟩

theorem shift_apply (x : ι → F) (z : F) (h : Admissible x z) (v : V ι F) :
    (shift x z h).val v = (v.1,v.2.1 + v.1 • x,v.2.2 + z*v.1 - B x v.2.1) :=
  shear_apply _ _ _

theorem exists_admissible {u : F} (hu : star u ≠ u) (x : ι → F) :
    ∃ z : F, Admissible x z := by
  obtain ⟨b,hb⟩ := Hermitian.trace_one hu
  refine ⟨-B x x * b,?_⟩
  rw [Admissible,star_mul,star_neg,star_B,mul_comm (star b),← mul_add,hb,mul_one]

end GI.Height.OuterBudget.Unitary
