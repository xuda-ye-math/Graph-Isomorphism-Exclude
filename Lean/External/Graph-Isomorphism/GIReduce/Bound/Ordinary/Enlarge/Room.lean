module

public import GIReduce.Bound.Ordinary.Enlarge.Stage

@[expose] public section

/-!
# Allowance for two controlled local actions

Each row contributes at most the parent's local logarithm times
a parameter power. Recording two such actions in the current top
requires one explicit monomial times the original frame scale.
The separate index bound for trivial initial top is kept visible.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

def squarePower (a : ℕ) := (degreePower a).product (degreePower a)

def rowPower (a : ℕ) : Monomial :=
  ⟨sparseExponent a 0 + ((squarePower a).param + (squarePower a).size + 1),1⟩

def reserve (a : ℕ) :=
  ((Monomial.mk 0 0).plus (rowPower a)).plus (rowPower a)

noncomputable def rowCost (F : Frame j) (b : Bool) (a : ℕ) :=
  maxRow F a * Nat.clog 2 (F.markCount b * F.markCount b)

include ord in
theorem row_cost :
    rowCost F b a ≤ F.scale * (rowPower a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have hn := mark_le (F := F) (b := b) ord
  have hx := (squarePower a).log_substitute (Scales.mk d) (N := j.measure)
    ((Nat.mul_le_mul hn hn).trans_eq
      (Monomial.product_eval (degreePower a) (degreePower a) _ _).symm)
  have hm : F.maxLog ≤ F.scale := by unfold Frame.scale; omega
  unfold rowCost maxRow
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) ((Nat.le_succ _).trans hx))
  simp only [rowPower,Monomial.eval,pow_one,pow_add]
  exact le_of_eq (by ac_rfl)

noncomputable def cost (a : ℕ) :=
  Nat.clog 2 (Nat.card (s.source w).Q) + rowCost F b a + rowCost F b a

include ord in
theorem cost_le :
    s.cost w a ≤ F.scale * (reserve a).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have top : Nat.clog 2 (Nat.card (s.source w).Q) ≤ F.scale :=
    (s.source w).top_order.trans (by unfold Frame.scale; omega)
  have hr := row_cost (F := F) (b := b) ord
  have h1 := Monomial.plus_eval (Monomial.mk 0 0) (rowPower a) (Scales.mk d).P_pos
    (Frame.log_pos j)
  have h2 := Monomial.plus_eval ((Monomial.mk 0 0).plus (rowPower a)) (rowPower a)
    (Scales.mk d).P_pos (Frame.log_pos j)
  apply le_trans _ (Nat.mul_le_mul_left F.scale ((Nat.add_le_add_right h1 _).trans h2))
  rw [Nat.mul_add,Nat.mul_add,show (Monomial.mk 0 0).eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
      = 1 by simp [Monomial.eval],mul_one]
  exact Nat.add_le_add (Nat.add_le_add top hr) hr

end GI.Faithful.Ordinary.Frame.Stage
