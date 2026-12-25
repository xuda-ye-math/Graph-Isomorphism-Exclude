module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Tensor products indexed by the factors of a layer

A matrix on the product basis has one entry for each pair of basis
tuples. Its entry is the product of the corresponding local entries.
The product-of-sums identity proves multiplicativity over any field.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup

variable {F I J K : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

namespace Tensor

def rows : (I → GL J F) →* Matrix (I → J) (I → J) F where
  toFun f := Matrix.of fun r s => ∏ i, f i (r i) (s i)
  map_one' := by
    ext r s
    rw [Matrix.of_apply,Matrix.one_apply]
    split
    · rename_i h
      subst s
      exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq _
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  map_mul' f g := by
    ext r s
    simp only [Matrix.of_apply,Pi.mul_apply,Units.val_mul,Matrix.mul_apply]
    rw [Fintype.prod_sum (κ := fun _ : I => J)
      (fun i j => f i (r i) j * g i j (s i))]
    simp only [Finset.prod_mul_distrib]

abbrev product : (I → GL J F) →* GL (I → J) F := rows.toHomUnits

def slot (i : I) : GL J F →* GL (I → J) F :=
  product.comp (MonoidHom.mulSingle (fun _ : I => GL J F) i)

theorem entry (i : I) (A : GL J F) (r s : I → J) :
    slot i A r s = ∏ j, (Pi.mulSingle (M := fun _ => GL J F) i A j) (r j) (s j) := rfl

theorem factor (i : I) (A : GL J F) (r s : I → J) :
    slot i A r s = A (r i) (s i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix J J F) (r j) (s j) := by
  rw [entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Pi.mulSingle_eq_same]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hj).1]
  rfl

theorem slot_scalar (i : I) (c : Fˣ) : slot i (scalar J c) = scalar (I → J) c := by
  have h : (slot i (scalar J c)).val = c.val • (slot i (1 : GL J F)).val := by
    ext r s
    rw [Matrix.smul_apply,factor,factor,coe_scalar,Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal,Matrix.smul_apply,Units.val_one,smul_mul_assoc]
  apply Units.ext
  rw [h,map_one,Units.val_one,Matrix.smul_one_eq_diagonal,coe_scalar,Matrix.scalar_apply]

theorem commute {i j : I} (hne : i ≠ j) (A B : GL J F) : Commute (slot i A) (slot j B) :=
  (Pi.mulSingle_commute (f := fun _ => GL J F) hne A B).map product

end Tensor

end GI.Auxiliary.SingleExponential.Central
