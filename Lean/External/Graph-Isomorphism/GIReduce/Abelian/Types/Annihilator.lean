module

public import GIReduce.Abelian.Types.PairRows

@[expose] public section

/-!
# Computing the annihilator of a local layer

A row list of joint operators is intersected with the constraints that
its first coordinate kills every row of the layer.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra Module

variable {F G V M : Type*} [Field F] [Group G]
    [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]

def localProbes (V : Type*) [AddCommGroup V] [Module F V]
    (c : Coordinates F M) (xs : List M) : List (Pairs F M V → F) :=
  (xs ×ˢ c.tests).map fun z : M × (M →ₗ[F] F) => ⇑(z.2.comp (leftEval F V z.1))

variable (σ : LinearRight F G M) (ρ : LinearRight F G V) (s : List G)
    [DecidableEq F] [FiniteDimensional F M] [FiniteDimensional F V]
    (c : Coordinates F M) (d : Coordinates F V) (xs : List M)

def killed := kernelRows (algebraRows σ ρ s c d) (localProbes V c xs)

theorem killed_lengths : (localProbes V c xs).length = xs.length * c.tests.length ∧
    (killed σ ρ s c d xs).length ≤
      c.gens.length * c.tests.length + d.gens.length * d.tests.length + 1 := by
  rw [killed,kernelRows_length]
  exact ⟨by simp only [localProbes,List.length_map,List.length_product],algebra_length σ ρ s c d⟩

theorem killed_iff (T : Pairs F M V) :
    T ∈ rowSpan F (killed σ ρ s c d xs) ↔ T ∈ operators σ ρ (listGroup s) ∧
      rowSpan F xs ≤ T.1.ker := by
  have hl (t : Pairs F M V → F) (ht : t ∈ localProbes V c xs) : LinearOnSpace ⊤ t := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact linearOnSpace_of_linearMap _ _
  rw [killed,kernelRows_correct hl le_top,algebra_span]
  apply and_congr_right
  intro _
  constructor
  · intro hh
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact c.separates (T.1 x) (fun t ht =>
      hh _ (List.mem_map.mpr ⟨(x,t),List.mem_product.mpr ⟨hx,ht⟩,rfl⟩))
  · intro hh t ht
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := List.mem_map.mp ht
    change t (T.1 x) = 0
    rw [LinearMap.mem_ker.mp (hh (row_mem (List.mem_product.mp hx).1)),map_zero]

end GI.Abelian.Types
