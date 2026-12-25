module

public import GIReduce.Abelian.Types.Annihilator
public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# An executable test for a simple type in a local layer

The test uses the same annihilator rows for every type being checked.
All decisions are equalities in the ground field.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M : Type*} [Field F] [Group G]
    [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]

variable (σ : LinearRight F G M) (ρ : LinearRight F G V) (s : List G)
    [DecidableEq F] [FiniteDimensional F M] [FiniteDimensional F V]
    (c : Coordinates F M) (d : Coordinates F V) (xs : List M)

def checks (d : Coordinates F V) (ts : List (Pairs F M V)) (e : V →ₗ[F] V) : Bool :=
  ts.all fun T => d.gens.all fun v => d.tests.all fun t => decide (t (T.2 (e v)) = 0)

omit [FiniteDimensional F M] [FiniteDimensional F V] in
theorem checks_iff (ts : List (Pairs F M V)) (e : V →ₗ[F] V) :
    checks d ts e = true ↔ ∀ T ∈ rowSpan F ts, ∀ v, T.2 (e v) = 0 := by
  simp only [checks,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h T ht v
    have hle : rowSpan F ts ≤ (rightEval F M (e v)).ker := by
      apply Submodule.span_le.mpr
      intro U hu
      apply LinearMap.mem_ker.mpr
      exact d.zero_of_gens (U.2.comp e) (fun u hu' =>
        d.separates (U.2 (e u)) (h U hu u hu')) v
    exact LinearMap.mem_ker.mp (hle ht)
  · intro h T ht v _ t _
    rw [h T (row_mem ht) v,map_zero]

def supported (a : Index ρ (listGroup s)) : Bool :=
  checks d (killed σ ρ s c d xs) a.val.val

theorem supported_iff [Finite M] [Finite V] (a : Index ρ (listGroup s))
    (hs : Semisimple ρ (listGroup s)) (hS : StableOn σ (listGroup s) (rowSpan F xs)) :
    supported σ ρ s c d xs a = true ↔ Occurs σ (rowSpan F xs) a := by
  rw [supported,checks_iff,supporter_criterion hs hS]
  constructor
  · exact fun h T ht hk => h T ((killed_iff σ ρ s c d xs T).mpr
      ⟨ht,fun x hx => LinearMap.mem_ker.mpr (hk x hx)⟩)
  · intro h T ht
    obtain ⟨ht,hk⟩ := (killed_iff σ ρ s c d xs T).mp ht
    exact h T ht fun _ hx => LinearMap.mem_ker.mp (hk hx)

end GI.Abelian.Types
