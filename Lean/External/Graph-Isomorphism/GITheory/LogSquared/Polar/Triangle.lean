module

public import GITheory.LogSquared.Polar.Propagation

@[expose] public section

/-!
# Strictly upper triangular parameter matrices
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

abbrev Positions (k : ℕ) := Σ j : Fin k, Fin j.val
abbrev Triangle (F : Type) (k : ℕ) := Positions k → F

theorem position_count (k : ℕ) : Fintype.card (Positions k) = k.choose 2 := by
  simp only [Positions,Fintype.card_sigma,Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,Nat.choose_succ_succ,Nat.choose_one_right,add_comm k (k.choose 2)]
    exact congrArg (· + k) ih

omit [Field F] in
theorem triangle_count [Finite F] : Nat.card (Triangle F k) = Nat.card F^(k.choose 2) := by
  unfold Triangle
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := Positions k),position_count]

def strict : Triangle F k →+ Square F k where
  toFun x := Matrix.of fun i j => if h : i < j then x ⟨j,⟨i.val,h⟩⟩ else 0
  map_zero' := by ext; simp
  map_add' := by
    intro x y
    ext i j
    simp only [of_apply,Matrix.add_apply,Pi.add_apply]
    split <;> simp

theorem strict_zero (x : Triangle F k) (h : j ≤ i) : strict x i j = 0 := by
  change (if h : i < j then x ⟨j,⟨i.val,h⟩⟩ else 0) = 0
  rw [dite_eq_right (not_lt.mpr h)]

theorem strict_read (x : Triangle F k) (j : Fin k) (i : Fin j.val) :
    strict x ⟨i.val,i.isLt.trans j.isLt⟩ j = x ⟨j,i⟩ := by
  have h : (⟨i.val,i.isLt.trans j.isLt⟩ : Fin k) < j := i.isLt
  simp [strict,h]

theorem strict_injective : Function.Injective (strict (F := F) (k := k)) := by
  intro x y he
  funext ⟨j,i⟩
  rw [← strict_read x j i,he,strict_read]

end GI.LogSquared.Polar
