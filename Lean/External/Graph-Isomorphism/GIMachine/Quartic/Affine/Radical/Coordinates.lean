module

public import GIReduce.Algebra.Finite.Radical
public import GIMachine.Quartic.Elimination.Data
public import GIMachine.Quartic.Affine.Radical.Sweep

@[expose] public section

/-!
# Regular matrices from basis coordinates

The multiplication table stores, for each ordered pair of basis
elements, one row of coordinates of their product. Fixing the first
element gives the transpose of its regular matrix.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module GI.FiniteAlgebra

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A)

abbrev basisTests := (Coordinates.fromBasis b).tests

theorem basisTests_length : (basisTests b).length = n := by
  simp [basisTests, Coordinates.fromBasis]

theorem basis_values (x : A) :
    Elimination.values (basisTests b) x = (List.finRange n).map fun i => (b.repr x i).val := by
  simp only [Elimination.values, basisTests, Coordinates.fromBasis, List.map_map,
    Function.comp_def, Basis.coord_apply]

theorem basis_row (x : A) :
    Elimination.row (basisTests b) x = Coeff.finVector (fun i => b.repr x i) := by
  rw [Elimination.row, basis_values]
  rfl

theorem initial_rows : Elimination.rows (basisTests b) ((List.finRange n).map b) =
    Coeff.finMatrix (1 : Square n (ZMod p)) := by
  simp only [Elimination.rows, Coeff.finMatrix, Coeff.matrix, List.map_map, Function.comp_def,
    basis_values, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]

def table :=
  Codec.nat.list.list.list.put ((List.finRange n).map fun i =>
    (List.finRange n).map fun j => Elimination.values (basisTests b) (b i * b j))

def block (i : Fin n) := Coeff.finMatrix (FiniteAlgebra.Radical.regular b (b i)).transpose

theorem table_eq : table b = Codec.nat.put n ++ (List.finRange n).flatMap (block b) := by
  unfold block
  simp only [table, Codec.list, List.length_map, List.length_finRange, List.flatMap_map,
    Coeff.finMatrix, Coeff.matrix, Matrix.transpose_apply, FiniteAlgebra.Radical.regular_entry,
    basis_values]

theorem regular_sum (x : A) (i j : Fin n) :
    FiniteAlgebra.Radical.regular b x i j =
      ∑ k, b.repr x k * FiniteAlgebra.Radical.regular b (b k) i j := by
  change Algebra.leftMulMatrix b x i j =
    ∑ k, b.repr x k * Algebra.leftMulMatrix b (b k) i j
  conv_lhs => rw [← b.sum_repr x, map_sum]
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]

end GI.RAM.Quartic.Affine.Radical
