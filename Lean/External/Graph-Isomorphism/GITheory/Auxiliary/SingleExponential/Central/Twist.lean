module

public import GITheory.Auxiliary.SingleExponential.Central.Clifford
public import GITheory.Auxiliary.SingleExponential.Central.Cycles
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# A matrix family for either scalar defect

Use the same subset basis in both cases. The scalar test takes the
identity branch in characteristic two. In the other branch the field
contains a half and the signed toggle formula applies.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Clifford

variable {X F : Type*} [LinearOrder X] [Fintype X] [Field F]

open Matrix.GeneralLinearGroup

variable [DecidableEq F] {a b : X} (hab : a ≠ b) (c : Fˣ) (hc : c ^ 2 = 1)

def matrix (i : Point a b) : Square X F := if c = 1 then 1 else z F a b i.val

include hc

omit [DecidableEq F] in
theorem negative_case (h : c ≠ 1) : c.val = -1 ∧ (2 : F) ≠ 0 := by
  have he : c.val ^ 2 = 1 := (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hc)
  have hn : c.val ≠ 1 := fun e => h (Units.ext e)
  have eq := (sq_eq_one_iff.mp he).resolve_left hn
  refine ⟨eq,fun e => hn ?_⟩
  rw [eq,neg_eq_iff_add_eq_zero,one_add_one_eq_two,e]

include hab

theorem matrix_cube (i : Point a b) : matrix c i ^ 3 = 1 := by
  unfold matrix
  split
  · exact one_pow _
  · rename_i h
    exact cube (negative_case c hc h).2 hab i.property.1.symm i.property.2.symm

def lift (hab : a ≠ b) (c : Fˣ) (hc : c ^ 2 = 1) (i : Point a b) : GL (Bits X) F :=
  ⟨matrix c i,matrix c i ^ 2,
    (pow_succ' _ 2).symm.trans (matrix_cube hab c hc i),
    (pow_succ _ 2).symm.trans (matrix_cube hab c hc i)⟩

theorem lift_cube (i : Point a b) : lift hab c hc i ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact matrix_cube hab c hc i

theorem lift_pair (i j : Point a b) (hij : i ≠ j) :
    (lift hab c hc i * lift hab c hc j) ^ 2 = scalar (Bits X) c := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_mul,coe_scalar]
  change (matrix c i * matrix c j)^2 = _
  by_cases h : c = 1
  · simp [matrix,h]
  obtain ⟨he,h₂⟩ := negative_case c hc h
  rw [matrix,matrix,ite_eq_right h,ite_eq_right h,
    negative h₂ hab i.property.1.symm i.property.2.symm j.property.1.symm j.property.2.symm
      (fun e => hij (Subtype.ext e)),he,map_neg,map_one]

end GI.Auxiliary.SingleExponential.Central.Clifford
