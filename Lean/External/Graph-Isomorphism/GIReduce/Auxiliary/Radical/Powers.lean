module

public import GITheory.Auxiliary.Radical.Layer
public import GIReduce.Auxiliary.Residue.Coordinates

@[expose] public section

/-!
# Computing the positive powers of the Jacobson radical

Reduce each product list before starting the next multiplication.
Each saved list has length at most the original dimension.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

open GI.Position.Batches

namespace Lists

variable [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F M)

open scoped Pointwise

def products (xs ys : List M) : List M := (xs ×ˢ ys).map fun p => p.1 * p.2

omit [DecidableEq F] in
theorem products_span (xs ys : List M) :
    rowSpan F (products xs ys) = rowSpan F xs * rowSpan F ys := by
  unfold rowSpan
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨⟨a,c⟩,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨a,(List.mem_product.mp ht).1,c,(List.mem_product.mp ht).2,rfl⟩
  · rintro ⟨a,ha,c,hc,rfl⟩
    exact List.mem_map.mpr ⟨(a,c),List.mem_product.mpr ⟨ha,hc⟩,rfl⟩

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def power : ℕ → List M
  | 0 => Computed.radicalRows b d
  | i+1 => echelon (products (power i) (Computed.radicalRows b d)) (Coordinates.fromBasis b).tests

theorem power_size (i : ℕ) : (power b d i).length ≤ n := by
  cases i with
  | zero => exact (Computed.radical b d).1
  | succ i =>
    rw [power]
    apply (echelon_length _ _).trans
    simp [Coordinates.fromBasis]

theorem power_span (i : ℕ) :
    rowSpan F (power b d i) = ((Ring.jacobson M)^(i+1)).restrictScalars F := by
  induction i with
  | zero =>
    rw [Nat.zero_add,Submodule.pow_one]
    exact (Computed.radical b d).2
  | succ i ih =>
    rw [power,(echelon_correct _ _ (fun v _ => (Coordinates.fromBasis b).separates v)).1,
      products_span,ih,(Computed.radical b d).2,Submodule.pow_succ (n := i+1),
      Ideal.restrictScalars_mul]

end Lists

end GI.Auxiliary.Radical
