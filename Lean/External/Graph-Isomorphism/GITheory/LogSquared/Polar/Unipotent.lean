module

public import GITheory.LogSquared.Polar.Amplify

@[expose] public section

/-!
# Two triangular subsets of the supported special linear group
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

theorem strict_upper (x : Triangle F k) : (1 + strict x).IsUpperTriangular := by
  intro a b h
  have hb : b < a := h
  rw [Matrix.add_apply,one_apply_ne hb.ne',strict_zero x hb.le,zero_add]

def up (x : Triangle F k) : SL(k,F) :=
  ⟨1 + strict x,by
    rw [det_of_isUpperTriangular (strict_upper x)]
    exact Finset.prod_eq_one fun i _ => by rw [Matrix.add_apply,one_apply_eq,strict_zero x le_rfl,add_zero]⟩

def down (x : Triangle F k) : SL(k,F) := SpecialLinearGroup.transpose (up x)

theorem up_inj : Function.Injective (up (F := F) (k := k)) := by
  intro x y h
  exact strict_injective (add_left_cancel (show 1 + strict x = 1 + strict y from congrArg Subtype.val h))

theorem down_inj : Function.Injective (down (F := F) (k := k)) := by
  intro x y h
  exact up_inj (Subtype.ext (transpose_injective (show (up x).valᵀ = (up y).valᵀ from
    congrArg Subtype.val h)))

theorem inverse_triangular [Finite F] {α : Type} [LinearOrder α] {f : Fin k → α}
    (x : SL(k,F)) (h : x.val.BlockTriangular f) : x⁻¹.val.BlockTriangular f := by
  have he : x⁻¹ = x^(orderOf x-1) := by
    symm
    rw [eq_inv_iff_mul_eq_one,← pow_succ,Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one]
  rw [he,SpecialLinearGroup.coe_pow]
  exact h.pow _

end GI.LogSquared.Polar
