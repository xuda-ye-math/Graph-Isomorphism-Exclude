module

public import GITheory.Auxiliary.Radical.Motion

@[expose] public section

/-!
# The affine action before taking the translation quotient

In inverse coordinates the exact formulas are B⁻¹ x P for the
linear action and B⁻¹ P − 1 for the defect. They compose in the
right action convention even before reduction.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable (g h : L.motions)

def raw := (L.post (L.P g).val).comp (L.pre ((L.B g)⁻¹).val)

theorem raw_val (x : L.U) : (L.raw g x).val = ((L.B g)⁻¹).val*x.val*(L.P g).val := rfl

theorem raw_one (x : L.U) : L.raw 1 x = x := by
  apply Subtype.ext
  rw [raw_val,map_one,map_one,inv_one,Units.val_one,one_mul,mul_one]

theorem raw_mul (x : L.U) : L.raw (g*h) x = L.raw h (L.raw g x) := by
  apply Subtype.ext
  simp only [raw_val,map_mul,mul_inv_rev,Units.val_mul,mul_assoc]

def errorUnit := (L.B g)⁻¹ * L.P g

theorem error_before : L.before (L.errorUnit g).val = 1 := by
  rw [errorUnit,Units.val_mul,map_mul,L.agree,← map_mul,Units.inv_mul,map_one]

def defect : L.U := ⟨(L.errorUnit g).val-1,
  L.before_eq.mp ((L.error_before g).trans (map_one L.before).symm)⟩

theorem defect_val : (L.defect g).val = ((L.B g)⁻¹).val*(L.P g).val-1 := rfl

theorem defect_one : L.defect 1 = 0 := by
  apply Subtype.ext
  rw [defect_val,map_one,map_one,inv_one,Units.val_one,one_mul,sub_self]
  rfl

theorem defect_mul : L.defect (g*h) = L.raw h (L.defect g) + L.defect h := by
  apply Subtype.ext
  rw [Submodule.coe_add,raw_val,defect_val,defect_val,defect_val,map_mul,map_mul,mul_inv_rev,
    Units.val_mul,Units.val_mul,mul_sub,sub_mul,mul_one,sub_add_sub_cancel]
  simp only [mul_assoc]

theorem raw_lower {x : L.U} (h : x ∈ L.lowerSpace) : L.raw g x ∈ L.lowerSpace :=
  L.post_lower _ (L.pre_lower _ h)

theorem diff_conjugate (r : L.matched) :
    let t := L.conjugate g r
    L.diff t = L.raw g (L.diff r) + L.pre t.val.2 (L.defect g) -
      L.post t.val.1 (L.defect g) := by
  intro t
  apply Subtype.ext
  let p := L.P g
  let b := L.B g
  have e₁ : (b⁻¹).val*p.val*t.val.1 = (b⁻¹).val*r.val.1*p.val := by
    change (b⁻¹).val*p.val*((p⁻¹).val*r.val.1*p.val) = _
    simp only [mul_assoc,Units.mul_inv_cancel_left]
  have e₂ : t.val.2*((b⁻¹).val*p.val) = (b⁻¹).val*r.val.2*p.val := by
    change (b⁻¹).val*r.val.2*b.val*((b⁻¹).val*p.val) = _
    simp only [mul_assoc,Units.mul_inv_cancel_left]
  change t.val.1-t.val.2 = (b⁻¹).val*(r.val.1-r.val.2)*p.val +
    t.val.2*((b⁻¹).val*p.val-1) - ((b⁻¹).val*p.val-1)*t.val.1
  rw [mul_sub,sub_mul,mul_sub,sub_mul,e₁,e₂,one_mul,mul_one]
  abel

end Layer

end GI.Auxiliary.Radical
