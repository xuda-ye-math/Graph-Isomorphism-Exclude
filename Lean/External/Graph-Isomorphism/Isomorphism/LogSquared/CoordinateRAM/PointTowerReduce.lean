module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerBlock

@[expose] public section

/-! # Scalar restriction preserves the normal representative in vector-major order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [Module K V]
    [IsScalarTower F K V] {k n : ℕ} (b : Basis (Fin k) F K)

theorem collapse (xs : List V) (cs : List (V →ₗ[K] K)) (z : V)
    (sep : ∀ x ∈ rowSpan K xs, (∀ c ∈ cs, c x = 0) → x = 0) :
    reduceRows (expand b xs) (cs.flatMap (block b)) z = reduceRows xs cs z := by
  let v := reduceRows (expand b xs) (cs.flatMap (block b)) z
  have fixed : reduceRows xs cs v = v := by
    apply normal
    intro pre c post he w hw hp hc
    dsimp only [v]
    rw [he]
    exact block_zero b xs pre post c w z hw hp hc
  have mem : z - v ∈ rowSpan K xs := by
    have h := sub_reduceRows (expand b xs) (cs.flatMap (block b)) z
    rw [expand_span] at h
    exact h
  have he := LinearMap.mem_ker.mp (reduceRows_zero xs cs sep mem)
  rw [map_sub,fixed] at he
  exact (sub_eq_zero.mp he).symm

theorem tower_reduce (a : Basis (Fin n) K V) (xs : List V) (z : V) :
    reduceRows (expand b xs) (Coordinates.fromBasis (tower b a)).tests z =
      reduceRows xs (Coordinates.fromBasis a).tests z := by
  rw [tower_tests]
  have h := collapse b xs (Coordinates.fromBasis a).tests z
    (fun x _ => (Coordinates.fromBasis a).separates x)
  simpa only [Transport.expanded,Coordinates.fromBasis,List.map_map,Function.comp_def,block]
    using h

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
