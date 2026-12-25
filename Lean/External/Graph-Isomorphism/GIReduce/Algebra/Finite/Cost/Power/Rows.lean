module

public import GIReduce.Algebra.Finite.Cost.Power.Base
public import GIReduce.Algebra.Finite.Cost.Bounds.Rates

@[expose] public section

set_option backward.proofsInPublic true

/-!
# Bounds for row reduction and the cut computations
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

variable {B : Base}

@[instance_reducible, scoped instance] def rowProgramObservationUnits
    {r t r₀ t₀ : ℕ}
    [Bound B r r₀] [Bound B t t₀] :=
  show Bound B (RowProgram.observationUnits r t) _ from by
    unfold RowProgram.observationUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramIntersectionUnits
    {r s t r₀ s₀ t₀ : ℕ}
    [Bound B r r₀] [Bound B s s₀] [Bound B t t₀] :=
  show Bound B (RowProgram.intersectionUnits r s t) _ from by
    unfold RowProgram.intersectionUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramCarryingUnits
    {g r s t g₀ r₀ s₀ t₀ : ℕ}
    [Bound B g g₀] [Bound B r r₀] [Bound B s s₀] [Bound B t t₀] :=
  show Bound B (RowProgram.carryingUnits g r s t) _ from by
    unfold RowProgram.carryingUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramEqualUnits
    {t t₀ : ℕ}
    [Bound B t t₀] :=
  show Bound B (RowProgram.equalUnits t) _ from by
    unfold RowProgram.equalUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramDiscardUnits
    {n t n₀ t₀ : ℕ}
    [Bound B n n₀] [Bound B t t₀] :=
  show Bound B (RowProgram.discardUnits n t) _ from by
    unfold RowProgram.discardUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramBasisUnits
    {p g t p₀ g₀ t₀ : ℕ}
    [Bound B p p₀] [Bound B g g₀] [Bound B t t₀] :=
  show Bound B (RowProgram.basisUnits p g t) _ from by
    unfold RowProgram.basisUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramPassUnits
    {p t p₀ t₀ : ℕ}
    [Bound B p p₀] [Bound B t t₀] :=
  show Bound B (RowProgram.passUnits p t) _ from by
    unfold RowProgram.passUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramProjectionUnits
    {p g t p₀ g₀ t₀ : ℕ}
    [Bound B p p₀] [Bound B g g₀] [Bound B t t₀] :=
  show Bound B (RowProgram.projectionUnits p g t) _ from by
    unfold RowProgram.projectionUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramCommonUnits
    {g t b g₀ t₀ b₀ : ℕ}
    [Bound B g g₀] [Bound B t t₀] [Bound B b b₀] :=
  show Bound B (RowProgram.commonUnits g t b) _ from by
    unfold RowProgram.commonUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramInspectUnits
    {p g t b e p₀ g₀ t₀ b₀ e₀ : ℕ}
    [Bound B p p₀] [Bound B g g₀] [Bound B t t₀] [Bound B b b₀] [Bound B e e₀] :=
  show Bound B (RowProgram.inspectUnits p g t b e) _ from by
    unfold RowProgram.inspectUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramRequirementUnits
    {r u t r₀ u₀ t₀ : ℕ}
    [Bound B r r₀] [Bound B u u₀] [Bound B t t₀] :=
  show Bound B (RowProgram.requirementUnits r u t) _ from by
    unfold RowProgram.requirementUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramLiftKernelUnits
    {g r u t g₀ r₀ u₀ t₀ : ℕ}
    [Bound B g g₀] [Bound B r r₀] [Bound B u u₀] [Bound B t t₀] :=
  show Bound B (RowProgram.liftKernelUnits g r u t) _ from by
    unfold RowProgram.liftKernelUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramLiftUnits
    {g r u t g₀ r₀ u₀ t₀ : ℕ}
    [Bound B g g₀] [Bound B r r₀] [Bound B u u₀] [Bound B t t₀] :=
  show Bound B (RowProgram.liftUnits g r u t) _ from by
    unfold RowProgram.liftUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramWindowProbeUnits
    {r l t r₀ l₀ t₀ : ℕ}
    [Bound B r r₀] [Bound B l l₀] [Bound B t t₀] :=
  show Bound B (RowProgram.windowProbeUnits r l t) _ from by
    unfold RowProgram.windowProbeUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramWindowUnits
    {g r l t g₀ r₀ l₀ t₀ : ℕ}
    [Bound B g g₀] [Bound B r r₀] [Bound B l l₀] [Bound B t t₀] :=
  show Bound B (RowProgram.windowUnits g r l t) _ from by
    unfold RowProgram.windowUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramJoinUnits
    {g t r s u g₀ t₀ r₀ s₀ u₀ : ℕ}
    [Bound B g g₀] [Bound B t t₀] [Bound B r r₀] [Bound B s s₀] [Bound B u u₀] :=
  show Bound B (RowProgram.joinUnits g t r s u) _ from by
    unfold RowProgram.joinUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramRoundUnits
    {t o b t₀ o₀ b₀ : ℕ}
    [Bound B t t₀] [Bound B o o₀] [Bound B b b₀] :=
  show Bound B (RowProgram.roundUnits t o b) _ from by
    unfold RowProgram.roundUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramAlgebraUnits
    {t g t₀ g₀ : ℕ}
    [Bound B t t₀] [Bound B g g₀] :=
  show Bound B (RowProgram.algebraUnits t g) _ from by
    unfold RowProgram.algebraUnits
    infer_instance

@[instance_reducible, scoped instance] def rowProgramSolveUnits
    {g t g₀ t₀ : ℕ}
    [Bound B g g₀] [Bound B t t₀] :=
  show Bound B (RowProgram.solveUnits g t) _ from by
    unfold RowProgram.solveUnits
    infer_instance

@[instance_reducible, scoped instance] def costGrowth
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (growth b) _ from by
    unfold growth
    infer_instance

@[instance_reducible, scoped instance] def costBranchCap
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (branchCap b) _ from by
    unfold branchCap
    infer_instance

@[instance_reducible, scoped instance] def costRankLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (rankLimit b) _ from by
    unfold rankLimit
    infer_instance

@[instance_reducible, scoped instance] def costInspectLimit
    {p b g p₀ b₀ g₀ : ℕ}
    [Bound B p p₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (inspectLimit p b g) _ from by
    unfold inspectLimit
    infer_instance

@[instance_reducible, scoped instance] def costInteriorLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (interiorLimit b) _ from by
    unfold interiorLimit
    infer_instance

@[instance_reducible, scoped instance] def costJoinLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (joinLimit b) _ from by
    unfold joinLimit
    infer_instance

@[instance_reducible, scoped instance] def costSplitLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (splitLimit b) _ from by
    unfold splitLimit
    infer_instance

@[instance_reducible, scoped instance] def costAlgebraLimit
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (algebraLimit b g) _ from by
    unfold algebraLimit
    infer_instance

@[instance_reducible, scoped instance] def costSolveLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (solveLimit b) _ from by
    unfold solveLimit
    infer_instance

@[instance_reducible, scoped instance] def costCarryingLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (carryingLimit b) _ from by
    unfold carryingLimit
    infer_instance

@[instance_reducible, scoped instance] def costIndexLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (indexLimit b) _ from by
    unfold indexLimit
    infer_instance

@[instance_reducible, scoped instance] def costSubspaceLimit
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (subspaceLimit b g) _ from by
    unfold subspaceLimit
    infer_instance

@[instance_reducible, scoped instance] def costAffineLimit
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (affineLimit b g) _ from by
    unfold affineLimit
    infer_instance

end GI.FiniteAlgebra.Dispatch.Cost.Power
