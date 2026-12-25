module

public import GIReduce.LogSquared.Coordinates.AxisUnit

@[expose] public section

/-! # Prime-field probes of a displayed simple matrix algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra Module
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (c : Basis (Fin k) (ZMod p) E) (b : Basis (Fin n) E V)

def cell (i j : Fin n) : End E V →ₗ[E] E where
  toFun A := LinearMap.toMatrixAlgEquiv b A i j
  map_add' A B := by rw [map_add]; rfl
  map_smul' a A := by rw [map_smul]; rfl

abbrev testGrid := ((List.finRange n ×ˢ List.finRange n) ×ˢ (Coordinates.fromBasis c).tests)

variable [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]

def matrixTests (l : Coordinates (ZMod p) (End E V)) : Coordinates (ZMod p) (End E V) where
  gens := l.gens
  spans := l.spans
  tests := (testGrid (n := n) c).map fun t =>
    t.2.comp ((cell b t.1.1 t.1.2).restrictScalars (ZMod p))
  separates A h := by
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_zero]
    ext i j
    apply (Coordinates.fromBasis c).separates
    intro f hf
    have ht : ((i,j),f) ∈ testGrid (n := n) c := by simp [testGrid,hf]
    exact h _ (List.mem_map_of_mem ht)

theorem cell_unit (i j r s : Fin n) :
    LinearMap.toMatrixAlgEquiv b (axisUnit b i j) r s =
      if r = i ∧ s = j then 1 else 0 := by
  rw [LinearMap.toMatrixAlgEquiv_apply,axisUnit_apply]
  by_cases h : s = j <;> simp [h,eq_comm,Finsupp.single_apply]

end TensorIndex

end GI.LogSquared.Coordinates.Native
end
