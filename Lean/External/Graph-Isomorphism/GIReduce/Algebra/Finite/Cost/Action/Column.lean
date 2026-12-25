module

public import GIReduce.Algebra.Finite.Cost.Action.Compute

@[expose] public section

/-!
# Coordinates for a homogeneous affine column

Use the first coordinate for the affine scalar. A basis of the
augmented space serves only to certify the explicit rows and
columns of the forward matrix.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Basis (Fin n) F V)

def column (a : F) (x : Fin n → F) : Fin (n+1) → F := Fin.cons a x

omit [Field F] in
@[simp] theorem column_zero (a : F) (x : Fin n → F) : column a x 0 = a := Fin.cons_zero _ _
omit [Field F] in
@[simp] theorem column_succ (a : F) (x : Fin n → F) (i : Fin n) :
    column a x i.succ = x i := Fin.cons_succ _ _ _

noncomputable def packed : (V × F) ≃ₗ[F] (Fin (n+1) → F) where
  toFun z := column z.2 (b.equivFun z.1)
  invFun f := (b.equivFun.symm (fun i => f i.succ),f 0)
  left_inv z := by simp
  right_inv f := by
    funext i
    cases i using Fin.cases <;> simp only [column_zero,column_succ,LinearEquiv.apply_symm_apply]
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.cases <;> simp

noncomputable def augmented := Basis.ofEquivFun (packed b)

theorem repr_augmented (z : V × F) :
    ⇑((augmented b).repr z) = column z.2 (b.repr z.1) := by
  funext i
  rw [augmented,Basis.ofEquivFun_repr_apply]
  rfl

theorem augmented_zero : augmented b 0 = (0,1) := by
  apply (augmented b).repr.injective
  ext i
  rw [Basis.repr_self,repr_augmented]
  cases i using Fin.cases <;> simp

theorem augmented_succ (j : Fin n) : augmented b j.succ = (b j,0) := by
  apply (augmented b).repr.injective
  ext i
  rw [Basis.repr_self,repr_augmented]
  cases i using Fin.cases <;> simp [Finsupp.single_apply]

end GI.FiniteAlgebra.ActionProgram
