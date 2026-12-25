module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Profile
public import GIReduce.Bound.Ordinary.Nonprincipal.Rates
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Budget

@[expose] public section

/-!
# The domain and order reserve of a reached mixed task

The permutation degree, total weight and marked row count are charged
directly to the root. There is no intermediate ordinary frame at a
vector split, and the new top may have larger order than the old one.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed

open GI.Bound GI.Simple GI.Height

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {y : State}

namespace Budget

private theorem size_power (T N k : ℕ) (hk : k ≠ 0) :
    N ≤ (Monomial.mk 0 k).eval T N := by
  rw [Monomial.eval,pow_zero,one_mul]
  exact Nat.le_self_pow hk _

variable (price : Budget t e)

include price

theorem power_le (j : Internal d) :
    (power e).eval (Scales.mk d).P j.measure ≤
      (OrbitSolver.domain t).eval (Scales.mk d).P j.measure := by
  refine le_trans ?_ ((price.domain d j.measure).trans ?_)
  · rw [packet,Monomial.substitute_eval]
    exact size_power _ _ _ (by decide)
  rw [OrbitSolver.domain,Monomial.substitute_eval]
  exact size_power _ _ 15 (by decide)

theorem self_raised (R : Frame j) : R.Raised R (OrbitSolver.domain t) t.depth := by
  refine ⟨((packet_original d _ e).trans (price.domain d _)).trans ?_,le_rfl,Nat.le_add_right _ _⟩
  rw [OrbitSolver.domain,Monomial.substitute_eval]
  exact size_power _ _ 15 (by decide)

end Budget

namespace Reached

variable (path : Reached R e y) (models : GI.CFSG.Factors)
    (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (price : Budget t e)

include path models est price

theorem domain_bound :
    y.topDomain ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  (y.domain_le (factor d e)).trans ((y.weight_le _).trans
    ((full_cost path models est).trans (price.power_le j)))

theorem mass_bound :
    y.mass ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  (full_mass path models est).trans (price.power_le j)

theorem cover_bound :
    y.cover + 2 ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  (full_degree path models est).trans (price.power_le j)

end Reached

end GI.Faithful.Ordinary.Frame.Mixed
