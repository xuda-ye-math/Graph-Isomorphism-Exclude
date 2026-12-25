module

public import GIE.Columns.Indices
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-! # How a matrix unit and a point basis vector transform -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

open Matrix
open scoped Kronecker

theorem singleTensor {J K : Type} [Field K] [Fintype J] [DecidableEq J]
    (D : Matrix J J K) (a b c d : J) :
    (Dᵀ * Matrix.single a b (1 : K) * D) c d = D a c * D b d := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply, ite_and, mul_ite, ite_mul]

theorem matrixUnit {J K : Type} [Field K] [DecidableEq J] {m : ℕ}
    (e : J × J ≃ Fin m) (i : Fin m) :
    Matrix.of (fun a b => (Pi.single i 1 : Fin m → K) (e (a,b))) =
      Matrix.single (e.symm i).1 (e.symm i).2 (1 : K) := by
  ext a b
  simp [Pi.single_apply, Matrix.single_apply, ← e.eq_symm_apply, Prod.ext_iff]
  exact if_congr (and_congr eq_comm eq_comm) rfl rfl

variable {K : Type} [Field K] {w : ℕ}

def tens (K : Type) [Field K] (w : ℕ) : Space K (Tensors K (Fin w)) :=
  Space.matrices (fourIndex w)

theorem tens_unit (D : Matrix (Fin w) (Fin w) K) (i j : Fin ((w*w)*(w*w))) :
    (tens K w).encode (liftMatrix D ((tens K w).basis i)) j =
    let a := (fourIndex w).symm i
    let b := (fourIndex w).symm j
    (D a.1.1 b.1.1 * D a.1.2 b.1.2) * (D a.2.1 b.2.1 * D a.2.2 b.2.2) := by
  let e := fourIndex w
  erw [Space.unit]
  change ((D ⊗ₖ D)ᵀ * Matrix.of (fun a b => (Pi.single i 1 : Fin _ → K) (e (a,b))) *
    (D ⊗ₖ D)) (e.symm j).1 (e.symm j).2 = _
  rw [matrixUnit,singleTensor]
  rfl

def two (K : Type) [Field K] (w : ℕ) : Space K (Pairs (Fin w) → K) :=
  Space.functions (pairIndex w)

def pairMap (g : Equiv.Perm (Fin w)) (j : Pairs (Fin w)) :=
  (Option.map g j.1,Option.map g j.2)

theorem pair_unit {G : Type} [Group G] (K : Type) [Field K] (ρ : G →* Equiv.Perm (Fin w))
    (g : G) (i j : Fin ((w+1)*(w+1))) :
    (two K w).encode ((pairAction K ρ).act g ((two K w).basis i)) j =
      if pairMap (ρ g) ((pairIndex w).symm j) = (pairIndex w).symm i then 1 else 0 := by
  erw [Space.unit]
  let x : Fin ((w+1)*(w+1)) → K := Pi.single i 1
  let y := pairMap (ρ g) ((pairIndex w).symm j)
  have eq := congrFun ((two K w).encode.apply_symm_apply x) (pairIndex w y)
  change ((two K w).encode.symm x) ((pairIndex w).symm (pairIndex w y)) = x _ at eq
  rw [Equiv.symm_apply_apply] at eq
  change ((two K w).encode.symm x) y = _
  rw [eq,show x = Pi.single i 1 from rfl,Pi.single_apply]
  exact if_congr (pairIndex w).eq_symm_apply.symm rfl rfl

end GIE.Columns
