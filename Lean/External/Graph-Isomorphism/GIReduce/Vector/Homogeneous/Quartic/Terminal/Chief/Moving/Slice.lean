module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Factors
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Isolating one matrix factor inside a generated algebra

To read a coefficient of an operator in an embedded matrix factor,
multiply on the two sides by matrix units and sum over their common
index. The sum commutes with every element of the matrix factor.
Multiplying it on the left by a matrix unit recovers one block.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Slice

open Module

variable {F X : Type} [Field F] [AddCommGroup X] [Module F X] {n : ℕ}
    (f : Matrix (Fin n) (Fin n) F →ₐ[F] End F X)

def unitAt (i j : Fin n) := f (Matrix.single i j 1)

theorem unit_mul (i j k : Fin n) :
    unitAt f i j * unitAt f j k = unitAt f i k := by
  rw [unitAt,unitAt,← map_mul,Matrix.single_mul_single_same,one_mul]
  rfl

theorem unit_zero (i j k l : Fin n) (hne : j ≠ k) :
    unitAt f i j * unitAt f k l = 0 := by
  rw [unitAt,unitAt,← map_mul,Matrix.single_mul_single_of_ne _ _ _ _ hne _,map_zero]

theorem unit_sum : ∑ i, unitAt f i i = 1 := by
  unfold unitAt
  rw [← map_sum,Matrix.sum_single_one,map_one]

variable (z : End F X) (r s : Fin n)

def coefficient := ∑ i, unitAt f i r * z * unitAt f s i

theorem left (a b : Fin n) :
    unitAt f a b * coefficient f z r s = unitAt f a r * z * unitAt f s b := by
  rw [coefficient,Finset.mul_sum,Finset.sum_eq_single b]
  · rw [← mul_assoc,← mul_assoc,unit_mul]
  · intro i _ hne
    rw [← mul_assoc,← mul_assoc,unit_zero _ _ _ _ _ (Ne.symm hne),zero_mul,zero_mul]
  · simp

theorem right (a b : Fin n) :
    coefficient f z r s * unitAt f a b = unitAt f a r * z * unitAt f s b := by
  rw [coefficient,Finset.sum_mul,Finset.sum_eq_single a]
  · rw [mul_assoc,unit_mul]
  · intro i _ hne
    rw [mul_assoc,unit_zero _ _ _ _ _ hne,mul_zero]
  · simp

theorem commutes (y : Matrix (Fin n) (Fin n) F) :
    Commute (coefficient f z r s) (f y) := by
  induction y using Matrix.induction_on' with
  | h_zero => rw [map_zero];exact Commute.zero_right _
  | h_add _ _ ha hb => rw [map_add];exact ha.add_right hb
  | h_std_basis i j x =>
    have hx : Matrix.single i j x = x • (Matrix.single i j (1 : F) : Matrix (Fin n) (Fin n) F) :=
      by rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hx,map_smul]
    change _ * (x • unitAt f i j) = (x • unitAt f i j) * _
    rw [mul_smul_comm,smul_mul_assoc,left,right]

theorem recover (h : ∀ i j, coefficient f z i j ∈ f.range) : z ∈ f.range := by
  have he : z = ∑ i, ∑ j, unitAt f i j * coefficient f z i j := by
    simp only [left,← Finset.mul_sum,← Finset.sum_mul,unit_sum,one_mul,mul_one]
  rw [he]
  exact f.range.sum_mem (fun i _ => f.range.sum_mem fun j _ =>
    f.range.mul_mem ⟨_,rfl⟩ (h i j))

end GI.Vector.Coordinates.ChiefSection.Slice

