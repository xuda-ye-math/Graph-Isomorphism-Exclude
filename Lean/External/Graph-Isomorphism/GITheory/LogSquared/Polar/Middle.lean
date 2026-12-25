module

public import GITheory.LogSquared.Polar.Unipotent

@[expose] public section

/-!
# Unique lower-times-upper products, without the order formula for SL
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

theorem up_diag (x : Triangle F k) (i : Fin k) : (up x).val i i = 1 := by
  change (1 + strict x) i i = 1
  rw [Matrix.add_apply,one_apply_eq,strict_zero x le_rfl,add_zero]

theorem identity_of_triangles (z : SL(k,F)) (hu : z.val.IsUpperTriangular)
    (hl : z.val.IsLowerTriangular) {x y : Triangle F k} (h : z * up x = up y) : z = 1 := by
  have hoff : ∀ i j, i ≠ j → z.val i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hl hlt
    exact hu hgt
  apply Subtype.ext
  change z.val = 1
  ext i j
  by_cases he : i = j
  · subst j
    have ha : (z.val * (up x).val) i i = 1 := by
      rw [← SpecialLinearGroup.coe_mul,h,up_diag]
    rw [Matrix.mul_apply,Finset.sum_eq_single i,up_diag,mul_one] at ha
    · rwa [Matrix.one_apply_eq]
    · exact fun a _ hne => by rw [hoff i a hne.symm,zero_mul]
    simp
  rw [hoff _ _ he,Matrix.one_apply_ne he]

def middle (p : Triangle F k × Triangle F k) := down p.1 * up p.2

theorem middle_inj [Finite F] : Function.Injective (middle (F := F) (k := k)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ he
  change down x * up y = down a * up b at he
  let z := (down a)⁻¹ * down x
  have hz : z * up y = up b := by rw [show z = _ from rfl,mul_assoc,he,inv_mul_cancel_left]
  have hu : z.val.IsUpperTriangular := by
    rw [show z = up b * (up y)⁻¹ from eq_mul_inv_of_mul_eq hz,SpecialLinearGroup.coe_mul]
    exact (strict_upper b).mul (inverse_triangular (up y) (strict_upper y))
  have hl : z.val.IsLowerTriangular := by
    have ha : (down a).val.IsLowerTriangular := (strict_upper a).transpose
    have hx : (down x).val.IsLowerTriangular := (strict_upper x).transpose
    exact (inverse_triangular (down a) ha).mul hx
  have h := identity_of_triangles z hu hl hz
  rw [h,one_mul] at hz
  have hxa := down_inj (inv_mul_eq_one.mp h).symm
  exact Prod.ext hxa (up_inj hz)

end GI.LogSquared.Polar
