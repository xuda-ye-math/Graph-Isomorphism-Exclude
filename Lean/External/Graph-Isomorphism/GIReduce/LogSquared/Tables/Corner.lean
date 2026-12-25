module

public import GIReduce.LogSquared.Tables.Paired

@[expose] public section

/-!
# Recovering a matrix from its retained corner
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Dense Matrix
open scoped MatrixGroups

variable {F : Type} [Field F] {m k n B E r : ℕ}

variable (P : Block F m k)

def complementMatrix := (1 : Rect F m m) - P.put * P.get

def corner (X : Rect F m m) := P.get * X * P.put

theorem corner_extend (X : Rect F k k) : corner P (Linear.extend P X) = X := by
  unfold corner Linear.extend
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,P.split,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,P.split,Matrix.one_mul,Matrix.mul_assoc,P.split,Matrix.mul_one]
  exact add_sub_cancel _ _

theorem extended_fixed (X : Rect F k k) :
    Linear.extend P X * complementMatrix P = complementMatrix P ∧
    complementMatrix P * Linear.extend P X = complementMatrix P := by
  have hg : P.get * complementMatrix P = 0 := by
    rw [complementMatrix,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,P.split,
      Matrix.one_mul,sub_self]
  have hp : complementMatrix P * P.put = 0 := by
    rw [complementMatrix,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,P.split,
      Matrix.mul_one,sub_self]
  unfold Linear.extend
  constructor
  · rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ P.get,hg,Matrix.mul_zero,add_zero]
  rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,
    Matrix.zero_mul,Matrix.zero_mul,add_zero]

theorem corner_unique {X Y : Rect F m m}
    (hx : X * complementMatrix P = complementMatrix P ∧ complementMatrix P * X = complementMatrix P)
    (hy : Y * complementMatrix P = complementMatrix P ∧ complementMatrix P * Y = complementMatrix P)
    (he : corner P X = corner P Y) : X = Y := by
  let Z := X - Y
  have ha : Z = Z * (P.put * P.get) := by
    have h : Z * complementMatrix P = 0 := by rw [show Z = _ from rfl,Matrix.sub_mul,hx.1,hy.1,sub_self]
    rwa [complementMatrix,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  have hb : Z = P.put * P.get * Z := by
    have h : complementMatrix P * Z = 0 := by rw [show Z = _ from rfl,Matrix.mul_sub,hx.2,hy.2,sub_self]
    rwa [complementMatrix,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h
  have hc : corner P Z = 0 := by
    unfold corner at *
    rw [show Z = _ from rfl,Matrix.mul_sub,Matrix.sub_mul,he,sub_self]
  apply sub_eq_zero.mp
  calc
    Z = P.put * P.get * Z * (P.put * P.get) := by rw [← hb,← ha]
    _ = P.put * corner P Z * P.get := by simp only [corner,Matrix.mul_assoc]
    _ = 0 := by rw [hc,Matrix.mul_zero,Matrix.zero_mul]

end GI.LogSquared.Star.Residual
