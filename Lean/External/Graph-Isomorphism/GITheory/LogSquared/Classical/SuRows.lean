module

public import GITheory.LogSquared.Classical.SuBlock

@[expose] public section

/-!
# The normalized unitary row and trace-zero central action
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

def central : Multiplicative (traceZero F) →* SU (Fin n) F where
  toFun t := shift 0 t.toAdd.val (by
    rw [Admissible,t.toAdd.property,B_zero,neg_zero])
  map_one' := shift_zero
  map_mul' t u := by
    rw [shift_mul,shift_eq_iff]
    simp

variable (d : Model F q)

theorem admissible (x : Col n F) : Admissible x (-(d.k * B x x)) := by
  rw [Admissible,star_neg,star_mul,star_B,mul_comm (B x x),← neg_add,← add_mul,d.trace,one_mul]

def row (x : Col n F) := shift x _ (admissible d x)

theorem row_mul (x y : Col n F) : row d x * row d y =
    central (ofAdd (pairing n d.k x y)) * row d (x+y) := by
  unfold row
  dsimp [central]
  rw [shift_mul,shift_mul,shift_eq_iff]
  refine ⟨(zero_add _).symm,?_⟩
  rw [zero_B,sub_zero]
  change _ = (d.k*B y x - star d.k*B x y) + _
  rw [add_B,B_add,B_add]
  linear_combination B x y * d.trace

theorem row_commute (x : Col n F) (t : Multiplicative (traceZero F)) :
    row d x * central t = central t * row d x := by
  unfold row
  dsimp [central]
  rw [shift_mul,shift_mul,shift_eq_iff]
  simp [add_comm]

theorem block_central (g : StatedSU n q F) (t : Multiplicative (traceZero F)) :
    smaller d g * central t = central t * smaller d g := by
  have hz : Admissible (0 : Col n F) t.toAdd.val := by
    rw [Admissible,t.toAdd.property,B_zero,neg_zero]
  have h := block_shift (invariant d g) (smaller d g) rfl 0 _ hz (by rwa [map_zero])
  rw [mul_inv_eq_iff_eq_mul] at h
  simpa only [map_zero,central,MonoidHom.coe_mk,OneHom.coe_mk] using h

theorem block_row (g : StatedSU n q F) (x : Col n F) :
    smaller d g * row d x = row d (act g x) * smaller d g := by
  have h := block_shift (invariant d g) (smaller d g) rfl x _ (admissible d x)
    (by rw [Admissible,invariant d]; exact admissible d x)
  rw [mul_inv_eq_iff_eq_mul] at h
  refine h.trans (congrArg (· * smaller d g) ?_)
  rw [row,shift_eq_iff,invariant d]
  exact ⟨rfl,rfl⟩

end
end GI.LogSquared.Classical.Twist.Data.Unitary
