module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Profiles
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Fourth
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Independence
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

@[expose] public section

/-!
# Constructing the fourth-power operators in ordinary matrix entries

Each successive matrix power is tabulated before the next product.
The two Kronecker operators use the deterministic exponents. Their
product is recorded in the ordered quadruple basis.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module Isotropic
open scoped TensorProduct Kronecker

variable {F R I : Type} [Field F] [DecidableEq R] (rs : List R)

def tabulate (A : Matrix R R F) : Matrix R R F :=
  let cells := load (rs ×ˢ rs) (fun p => A p.1 p.2)
  Matrix.of fun i j => lookup (i,j) cells

theorem tabulate_eq (hr : Listing rs) (A : Matrix R R F) : tabulate rs A = A := by
  ext i j
  exact lookup_load _ (fun p : R × R => A p.1 p.2) (i,j)
    (List.mem_product.mpr ⟨hr.full i,hr.full j⟩)

variable [Fintype R]

def powers (A : Matrix R R F) : ℕ → Matrix R R F
  | 0 => 1
  | n+1 => tabulate rs (powers A n * A)

theorem powers_eq (hr : Listing rs) (A : Matrix R R F) (n : ℕ) : powers rs A n = A ^ n := by
  induction n with
  | zero => rw [powers,pow_zero]
  | succ n ih => rw [powers,tabulate_eq _ hr,ih,pow_succ]

def operator (z : Profile) (A : Matrix R R F) : Matrix (Four R) (Four R) F :=
  (powers rs A z.a ⊗ₖ powers rs A z.b) ⊗ₖ (powers rs A z.c ⊗ₖ powers rs A z.d)

def family (r : ℕ) [Fact r.Prime] (B : I → Matrix R R F) (ij : I × I) :=
  tabulate ((rs ×ˢ rs) ×ˢ (rs ×ˢ rs))
    (operator rs (plane r).1 (B ij.1) * operator rs (plane r).2 (B ij.2))

variable {V : Type} [AddCommGroup V] [Module F V] (a : Basis R F V)

theorem tensor_matrix (A B : End F V) :
    LinearMap.toMatrixAlgEquiv (a.tensorProduct a) (TensorProduct.map A B) =
      LinearMap.toMatrixAlgEquiv a A ⊗ₖ LinearMap.toMatrixAlgEquiv a B :=
  TensorProduct.toMatrix_map a a a a A B

theorem operator_matrix (hr : Listing rs) (z : Profile) (A : End F V) :
    operator rs z (LinearMap.toMatrixAlgEquiv a A) =
      LinearMap.toMatrixAlgEquiv (fourBasis a) (z.op A) := by
  simp only [operator,powers_eq rs hr,fourBasis,Profile.op,tensor_matrix,map_pow]

theorem family_matrix (hr : Listing rs) (r : ℕ) [Fact r.Prime]
    (B : I → Matrix R R F) (b : Basis I F (End F V))
    (hb : ∀ i, B i = LinearMap.toMatrixAlgEquiv a (b i)) (ij : I × I) :
    family rs r B ij = LinearMap.toMatrixAlgEquiv (fourBasis a)
      (operators (plane r).1 (plane r).2 b ij) := by
  rw [family,tabulate_eq _ hr.prod.prod,hb,hb,operator_matrix rs a hr,operator_matrix rs a hr,
    operators,map_mul]

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
