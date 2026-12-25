module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Budget
public import GIReduce.Vector.Homogeneous.Quartic.Split.Enlarged

@[expose] public section

/-!
# Admissibility and weight of a synchronized job

Every label uses the same full stabilizer image, including the label
chosen for the denominator probe. Its width remains the old slot width.
The displayed permutation top has precisely the reached top order.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

open GI.Bound GI.Simple GI.Height GI.Abelian.Preliminary GI.Vector.Homogeneous

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} (a : FullAttachment R t e)

abbrev weights := Relative.blockWeights a.parent.prime a.parent.dim a.labels

theorem visible_eq : a.parent.problem.visibleState a.system a.base = a.profile :=
  a.parent.problem.visibleState_eq a.system a.base

theorem visible_reached : Mixed.Reached R e (a.parent.problem.visibleState a.system a.base) :=
  a.visible_eq.symm ▸ a.reached

theorem admissible (i : a.labels) :
    Admissible (a.parent.problem.fullFactors a.system a.base i) (a.weights i) :=
  a.parent.problem.block_admissible a.system a.base i

theorem count_le : Fintype.card a.labels ≤ total a.weights :=
  a.parent.problem.block_count a.system a.base

theorem positive : 1 ≤ total a.weights :=
  a.parent.problem.block_nonempty a.system a.base

theorem local_bound (i : a.labels) :
    Nat.clog 2 (Nat.card (a.parent.problem.fullFactors a.system a.base i)) ≤ R.maxLog :=
  (bits_le _ i).trans a.reached.localOrder

variable (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e)

include models est price

theorem domain_bound : a.parent.top + Fintype.card a.labels ≤
    (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  Mixed.Reached.domain_bound a.reached models est price

theorem top_bound : Nat.clog 2 (Nat.card (a.parent.problem.visible a.system).range) ≤
    R.topLog + CurrentTop.parameter d j.measure ^ t.depth :=
  Mixed.Reached.top a.visible_reached models est price

theorem total_bound : total a.weights ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  Mixed.Reached.mass_bound a.reached models est price

theorem chart_bound : a.parent.top + Fintype.card a.labels +
    Fintype.card a.labels * a.parent.width + 2 ≤
    (OrbitSolver.domain t).eval (Scales.mk d).P j.measure :=
  Mixed.Reached.cover_bound a.reached models est price

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment
