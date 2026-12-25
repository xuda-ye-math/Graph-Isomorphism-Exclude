module

public import GITheory.Group.Suzuki.Action.Binary
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Suzuki translations and their squares

The translations are parametrized by two field elements. The first
coordinate is additive. The square depends only on that coordinate and
runs through every central translation as the parameter varies.
-/

namespace GI.Suzuki

open Matrix
variable {F : Type*} [Field F] (π : F ≃+* F)

noncomputable def shift (a b : F) : group π :=
  ⟨translation π a b,Subgroup.subset_closure (Or.inl ⟨a,b,rfl⟩)⟩

theorem shift_matrix (a b : F) : (shift π a b).val.val = S π a b := rfl

theorem shift_eq_iff {a b c d : F} : shift π a b = shift π c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg (fun g : group π => g.val.val 1 0) h,
      congrArg (fun g : group π => g.val.val 2 0) h⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem shift_zero : shift π 0 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change S π 0 0 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S]

variable {π} (hπ : ∀ x, π (π x) = x^2)

include hπ

theorem shift_mul (a b c d : F) :
    shift π a b * shift π c d = shift π (a+c) (b+d+π a*c) := by
  let _ : CharP F 2 := charP hπ
  apply Subtype.ext
  apply Units.ext
  change S π a b * S π c d = S π (a+c) (b+d+π a*c)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S,Matrix.mul_apply,Fin.sum_univ_four,hπ] <;> ring_nf <;> reduce_mod_char!

theorem twice (a : F) : a+a = 0 := by rw [← two_mul,char_two hπ,zero_mul]

theorem shift_inv (a b : F) : (shift π a b)⁻¹ = shift π a (b+π a*a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [shift_mul hπ,twice hπ,← add_assoc b,twice hπ,zero_add,twice hπ,shift_zero]

theorem shift_sq (a b : F) : shift π a b ^ 2 = shift π 0 (a * π a) := by
  rw [sq,shift_mul hπ,twice hπ,twice hπ,zero_add,mul_comm]

theorem shift_four (a b : F) : shift π a b ^ 4 = 1 := by
  change shift π a b ^ (2*2) = 1
  rw [pow_mul,shift_sq hπ,shift_sq hπ,zero_mul,shift_zero]

theorem weight_surjective : Function.Surjective (fun a : F => a * π a) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0,by simp [hy]⟩
  refine ⟨π y / y,?_⟩
  change π y / y * π (π y / y) = y
  rw [map_div₀,hπ]
  have hp : π y ≠ 0 := (map_ne_zero_iff π π.injective).mpr hy
  field_simp

end GI.Suzuki
