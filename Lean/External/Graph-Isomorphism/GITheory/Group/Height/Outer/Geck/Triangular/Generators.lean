module

public import GITheory.Group.Height.Outer.Geck.Triangular.Decomposition
public import GITheory.Group.Height.Outer.Geck.Triangular.Relations

@[expose] public section

/-!
# Specializing triangular generation to the Geck matrices

The off-diagonal mixed equation is stated for the mapped matrices.
The diagonal equation and all Cartan actions follow directly from
the integral relations.
-/

namespace GI.Geck.Bruhat

open RootPairing LieSubalgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) [Fintype ι] [P.IsReduced] (K : Type*) [Field K]

theorem triangular_of_mixed (hm : ∀ i j : b.support, i ≠ j → ⁅E K i,F K j⁆ = 0) :
    (adjoint b K).toSubmodule =
      Submodule.span K (Set.range (H (b := b) K)) ⊔
      Submodule.span K {x | ∃ w i, nested (E (b := b) K) w i = x} ⊔
      Submodule.span K {x | ∃ w i, nested (F (b := b) K) w i = x} := by
  refine triangular_span (H K) (E K) (F K) (lie_H_H K) ?_ ?_ ?_
  · intro i j
    rw [lie_H_E]
    exact LieSubalgebra.smul_mem _ _ (subset_lieSpan (Set.mem_range_self j))
  · intro i j
    rw [lie_H_F]
    exact LieSubalgebra.smul_mem _ _ (subset_lieSpan (Set.mem_range_self j))
  intro i j
  rcases eq_or_ne i j with rfl|h
  · rw [lie_E_F_same]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [hm i j h]
  exact Submodule.zero_mem _

theorem triangular_of_integral (hm : ∀ i j : b.support,
    i ≠ j → ⁅GeckConstruction.e i,GeckConstruction.f j⁆ = 0) :
    (adjoint b K).toSubmodule =
      Submodule.span K (Set.range (H (b := b) K)) ⊔
      Submodule.span K {x | ∃ w i, nested (E (b := b) K) w i = x} ⊔
      Submodule.span K {x | ∃ w i, nested (F (b := b) K) w i = x} :=
  triangular_of_mixed b K (fun i j h => lie_E_F_of_zero K (hm i j h))

end GI.Geck.Bruhat
