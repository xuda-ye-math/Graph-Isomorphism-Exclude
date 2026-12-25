module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Idempotent
public import GITheory.Auxiliary.SingleExponential.Pair
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# The matrix test for matching left ideals

The labels permute columns. The first unit multiplies every entry
on the right. The second unit performs row operations over the given
algebra. The action commutes with both operations.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

namespace IdealTest

open Matrix

variable {C Z G F : Type} [Ring C] [Group G] [Field F] [Algebra F C]
    [Fintype Z] [DecidableEq Z] (ρ : RightAction G Z)

abbrev RowOps (Z C : Type) := (Matrix Z Z C)ᵐᵒᵖ

scoped instance rowModule : Module (RowOps Z C)ᵐᵒᵖ (Matrix Z Z C) :=
  Module.compHom _ (RingEquiv.opOp (Matrix Z Z C)).symm.toRingHom

theorem rows (T : RowOps Z C) (A : Matrix Z Z C) :
    op T • A = T.unop * A := rfl

scoped instance rowTower : IsScalarTower F (RowOps Z C)ᵐᵒᵖ (Matrix Z Z C) :=
  ⟨fun a T M => smul_mul_assoc a T.unop.unop M⟩

def shift (g : G) (M : Matrix Z Z C) : Matrix Z Z C :=
  Matrix.of fun i j => M i (ρ.act j g⁻¹)

def change (g : G) : Matrix Z Z C ≃ₗ[F] Matrix Z Z C where
  toFun := shift ρ g
  invFun := shift ρ g⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    ext i j
    simp only [shift,Matrix.of_apply,inv_inv,← ρ.act_mul,mul_inv_cancel,ρ.act_one]
  right_inv M := by
    ext i j
    simp only [shift,Matrix.of_apply,inv_inv,← ρ.act_mul,inv_mul_cancel,ρ.act_one]

def action : ProjectiveRight F G (Matrix Z Z C) where
  act := change ρ
  act_mul g h := ⟨1,fun M => by
    rw [Units.val_one,one_smul]
    ext i j
    change M i (ρ.act j (g*h)⁻¹) = M i (ρ.act (ρ.act j h⁻¹) g⁻¹)
    rw [_root_.mul_inv_rev,ρ.act_mul]⟩

def pair : Pair F G (Matrix Z Z C) C (RowOps Z C) where
  D :=
    { action := action ρ
      one := fun M => by
        ext i j
        change M i (ρ.act j (1 : G)⁻¹) = M i j
        rw [inv_one,ρ.act_one]
      commutes := fun _ _ _ => rfl }
  commutes g M T := by
    rw [rows,rows]
    ext i j
    rfl
  cross a T M := by
    rw [rows,rows,Matrix.op_smul_eq_mul_diagonal,Matrix.op_smul_eq_mul_diagonal,
      Matrix.mul_assoc]

theorem move (g : G) (s : Cˣ) (T : (RowOps Z C)ˣ) (M : Matrix Z Z C) (i j : Z) :
    ((pair (F := F) ρ).move g s T M) i j =
      (T.val.unop * M) i (ρ.act j g⁻¹) * s.val := by
  rw [Pair.move_apply,Context.move_apply,← (pair (F := F) ρ).cross]
  rw [rows]
  rfl

end IdealTest

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
