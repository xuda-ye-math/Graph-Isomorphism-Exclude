module

public import GITheory.Auxiliary.SingleExponential.Central.Toggle
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Cubic matrices with negative pair square

The difference of two signed toggles has square twice the identity.
Products of consecutive differences, divided by two, give the matrices
for the normalized lifts in the nontrivial scalar case.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Clifford

variable {X F : Type*} [LinearOrder X] [Fintype X] [Field F]

def diff (F : Type*) [Field F] (a b : X) := e F a - e F b

def z (F : Type*) [Field F] (a b i : X) :=
  (2 : F)⁻¹ • (diff F a b * diff F b i)

variable {a b i j : X}

theorem diff_square (F : Type*) [Field F] (hab : a ≠ b) :
    diff F a b * diff F a b = (2 : F) • (1 : Square X F) := by
  simp only [diff,sub_mul,mul_sub,involution,anticommute F hab,two_smul]
  abel

theorem diff_disjoint (F : Type*) [Field F] (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) :
    diff F a b * diff F i j = -(diff F i j * diff F a b) := by
  simp only [diff,sub_mul,mul_sub,anticommute F hai,anticommute F haj,
    anticommute F hbi,anticommute F hbj]
  abel

theorem adjacent (F : Type*) [Field F] (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    diff F b i * diff F a b = -(diff F a b * diff F b i) - (2 : F) • (1 : Square X F) := by
  simp only [diff,sub_mul,mul_sub,anticommute F hab,anticommute F hai,
    anticommute F hbi,involution,two_smul]
  abel

theorem sandwich (F : Type*) [Field F] (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    diff F a b * diff F b i * diff F a b = -((2 : F) • (diff F a b + diff F b i)) := by
  rw [mul_assoc,adjacent F hab hai hbi,mul_sub,mul_neg,← mul_assoc,diff_square F hab,
    Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,smul_add]
  abel

variable (h₂ : (2 : F) ≠ 0)

include h₂

theorem product (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) (j : X) :
    z F a b i * z F a b j =
      -((2 : F)⁻¹ • ((diff F a b + diff F b i) * diff F b j)) := by
  rw [z,z,Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,sandwich F hab hai hbi,
    neg_mul,Matrix.smul_mul,smul_neg,inv_smul_smul₀ h₂,smul_neg]

theorem z_square (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    z F a b i * z F a b i = -z F a b i - 1 := by
  rw [product h₂ hab hai hbi,add_mul,diff_square F hbi,smul_add,inv_smul_smul₀ h₂,z]
  abel

theorem cube (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) : z F a b i ^ 3 = 1 := by
  rw [pow_succ,pow_two,z_square h₂ hab hai hbi,sub_mul,neg_mul,z_square h₂ hab hai hbi,one_mul]
  abel

theorem negative (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) (haj : a ≠ j)
    (hbj : b ≠ j) (hij : i ≠ j) : (z F a b i * z F a b j)^2 = -1 := by
  have he : diff F a b + diff F b i = diff F a i := by
    rw [diff,diff,diff,sub_add_sub_cancel]
  rw [product h₂ hab hai hbi,he,pow_two,neg_mul_neg,Matrix.smul_mul,Matrix.mul_smul,
    ← mul_assoc,mul_assoc (diff F a i) (diff F b j) (diff F a i),
    diff_disjoint F hab.symm hbi haj.symm hij.symm,mul_neg,neg_mul,← mul_assoc,
    diff_square F hai,Matrix.smul_mul,one_mul,Matrix.smul_mul,diff_square F hbj,
    smul_neg,inv_smul_smul₀ h₂,smul_neg,inv_smul_smul₀ h₂]

end GI.Auxiliary.SingleExponential.Central.Clifford
