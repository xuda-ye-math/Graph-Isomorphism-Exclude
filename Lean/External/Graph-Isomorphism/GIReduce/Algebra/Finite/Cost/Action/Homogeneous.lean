module

public import GIReduce.Algebra.Finite.Cost.Action.Column

@[expose] public section

/-!
# Building homogeneous matrices from generator translations
-/

namespace GI.FiniteAlgebra.ActionProgram

open Arithmetic (Square)
open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {n : ℕ} (b : Basis (Fin n) F V) (ρ : LinearRight F G V)
    (f : G → V) (hf : ρ.Cocycle f)

def block (M : Square F n) (v : Fin n → F) : Square F (n+1) :=
  Matrix.of (column (column 1 (fun _ => 0)) (fun i => column (v i) (M i)))

theorem block_eq (g : G) :
    block (matrix b ρ g) (b.repr (f g)) =
      matrix (augmented b) (ρ.homogenize f hf) g := by
  ext i j
  rw [matrix_eq,matrix_eq,LinearMap.toMatrix_apply,repr_augmented]
  cases j using Fin.cases with
  | zero =>
    rw [augmented_zero,ρ.homogenize_one]
    cases i using Fin.cases <;> simp [block,LinearRight.affine]
  | succ j =>
    rw [augmented_succ]
    have he : (ρ.homogenize f hf).act g (b j,0) = (ρ.act g (b j),0) := by
      change (ρ.act g (b j) + (0:F) • f g,(0:F)) = _
      rw [zero_smul,add_zero]
    rw [he]
    cases i using Fin.cases <;> simp [block,LinearMap.toMatrix_apply]

def affineInput (s : List G) :=
  s.map fun g =>
    (g,block (matrix b ρ g) (fun i => Coordinates.probe b i (f g)))

theorem affineInput_eq (s : List G) :
    affineInput b ρ f s = input (augmented b) (ρ.homogenize f hf) s :=
  List.map_congr_left fun g _ => Prod.ext rfl (block_eq b ρ f hf g)

theorem oneColumn (v : V) :
    column 1 (b.repr v) = ⇑((augmented b).repr (v,1)) := (repr_augmented b (v,1)).symm

theorem extractColumn (g : G) (v : V) (i : Fin n) :
    (augmented b).repr ((ρ.homogenize f hf).act g (v,1)) i.succ =
      b.repr (ρ.act g v + f g) i := by
  rw [repr_augmented,ρ.homogenize_one,column_succ]
  rfl

end GI.FiniteAlgebra.ActionProgram
