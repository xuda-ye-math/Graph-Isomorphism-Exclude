module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# Doubling the local matrix space

Place a cubic matrix and its inverse on the diagonal. The pair square
is unchanged on the second block because it is its own inverse. A
fixed exchange of the two blocks now realizes simultaneous inversion
of all the displayed cubic generators.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup

variable {F I J K : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

namespace Block

def rows : (Bool → GL I F) →* Matrix (I × Bool) (I × Bool) F where
  toFun f := Matrix.blockDiagonal fun i => (f i).val
  map_one' := Matrix.blockDiagonal_one
  map_mul' _ _ := Matrix.blockDiagonal_mul _ _

abbrev embed : (Bool → GL I F) →* GL (I × Bool) F := rows.toHomUnits

theorem scalar_eq (c : Fˣ) :
    embed (fun _ : Bool => scalar I c) = scalar (I × Bool) c := by
  apply Units.ext
  change Matrix.blockDiagonal (fun _ : Bool => Matrix.scalar I c.val) = Matrix.scalar _ c.val
  simp only [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact (Matrix.blockDiagonal_smul c.val (1 : Bool → Matrix I I F)).trans
    (congrArg (c.val • ·) Matrix.blockDiagonal_one)

def pair (A : GL I F) := embed (fun b => if b then A⁻¹ else A)

theorem cube {A : GL I F} (ha : A ^ 3 = 1) : pair A ^ 3 = 1 := by
  rw [pair,← map_pow,← map_one embed]
  apply congrArg embed
  funext b
  cases b <;> simp [ha,inv_pow]

theorem square {A B : GL I F} {c : Fˣ} (hc : c^2 = 1)
    (hab : (A * B)^2 = scalar I c) (hba : (B * A)^2 = scalar I c) :
    (pair A * pair B)^2 = scalar (I × Bool) c := by
  rw [pair,pair,← map_mul,← map_pow,← scalar_eq]
  apply congrArg embed
  funext b
  cases b
  · exact hab
  change (A⁻¹ * B⁻¹)^2 = _
  have he : c⁻¹ = c := (eq_inv_of_mul_eq_one_left ((pow_two c).symm.trans hc)).symm
  rw [← mul_inv_rev,inv_pow,hba,← map_inv,he]

def exchange (I : Type) : Equiv.Perm (I × Bool) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype I] [DecidableEq I] in
@[simp] theorem exchange_square : exchange I * exchange I = 1 := by
  ext x <;> simp [exchange]

theorem entry (f : Bool → GL I F) (s t : I × Bool) :
    embed f s t = if s.2 = t.2 then f s.2 s.1 t.1 else 0 := rfl

theorem reverse (A : GL I F) (s t : I × Bool) :
    (pair A)⁻¹ (exchange I s) (exchange I t) = pair A s t := by
  rw [pair,← map_inv embed,entry,entry]
  rcases s with ⟨s,_|_⟩ <;> rcases t with ⟨t,_|_⟩ <;> simp [exchange]

end Block

end GI.Auxiliary.SingleExponential.Central
