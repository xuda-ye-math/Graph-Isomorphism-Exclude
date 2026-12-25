module

public import GIReduce.Algebra.Finite.Cost.Power.Permutation
public import GIReduce.Algebra.Finite.Cost.Preimage.Policy

@[expose] public section

set_option backward.proofsInPublic true

/-!
# Power bounds for scalar and additive fibers
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

variable {B : Base}

@[instance_reducible, scoped instance] def scalarProgramBits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.bits s) _ from by
    unfold ScalarProgram.bits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramPowUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.powUnits s) _ from by
    unfold ScalarProgram.powUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramOperatorBits
    {p t p₀ t₀ : ℕ}
    [Bound B p p₀] [Bound B t t₀] :=
  show Bound B (ScalarProgram.operatorBits p t) _ from by
    unfold ScalarProgram.operatorBits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramScoreUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.scoreUnits s) _ from by
    unfold ScalarProgram.scoreUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramDigitUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.digitUnits s) _ from by
    unfold ScalarProgram.digitUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramStepUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.stepUnits s) _ from by
    unfold ScalarProgram.stepUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramLiftOneUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.liftOneUnits s) _ from by
    unfold ScalarProgram.liftOneUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramCombineUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.combineUnits s) _ from by
    unfold ScalarProgram.combineUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramLiftUnits
    {s s₀ : ℕ}
    [Bound B s s₀] :=
  show Bound B (ScalarProgram.liftUnits s) _ from by
    unfold ScalarProgram.liftUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramSuccessUnits
    {s g s₀ g₀ : ℕ}
    [Bound B s s₀] [Bound B g g₀] :=
  show Bound B (ScalarProgram.successUnits s g) _ from by
    unfold ScalarProgram.successUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramComponentUnits
    {s g s₀ g₀ : ℕ}
    [Bound B s s₀] [Bound B g g₀] :=
  show Bound B (ScalarProgram.componentUnits s g) _ from by
    unfold ScalarProgram.componentUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramImageUnits
    {s g s₀ g₀ : ℕ}
    [Bound B s s₀] [Bound B g g₀] :=
  show Bound B (ScalarProgram.imageUnits s g) _ from by
    unfold ScalarProgram.imageUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramUnits
    {s g s₀ g₀ : ℕ}
    [Bound B s s₀] [Bound B g g₀] :=
  show Bound B (ScalarProgram.units s g) _ from by
    unfold ScalarProgram.units
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramPrepareUnits
    {s g w s₀ g₀ w₀ : ℕ}
    [Bound B s s₀] [Bound B g g₀] [Bound B w w₀] :=
  show Bound B (ScalarProgram.prepareUnits s g w) _ from by
    unfold ScalarProgram.prepareUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramCompleteUnits
    {d b a r d₀ b₀ a₀ r₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] [Bound B r r₀] :=
  show Bound B (ScalarProgram.completeUnits d b a r) _ from by
    unfold ScalarProgram.completeUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramKernelUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (ScalarProgram.kernelUnits d b) _ from by
    unfold ScalarProgram.kernelUnits
    infer_instance

@[instance_reducible, scoped instance] def scalarProgramChainUnits
    {d b g n d₀ b₀ g₀ n₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] [Bound B n n₀] :=
  show Bound B (ScalarProgram.chainUnits d b g n) _ from by
    unfold ScalarProgram.chainUnits
    infer_instance

@[instance_reducible, scoped instance] def additiveProgramDetectUnits
    {d b m d₀ b₀ m₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B m m₀] :=
  show Bound B (AdditiveProgram.detectUnits d b m) _ from by
    unfold AdditiveProgram.detectUnits
    infer_instance

@[instance_reducible, scoped instance] def additiveProgramUnits
    {d b k e p d₀ b₀ k₀ e₀ p₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B k k₀] [Bound B e e₀] [Bound B p p₀] :=
  show Bound B (AdditiveProgram.units d b k e p) _ from by
    unfold AdditiveProgram.units
    infer_instance

@[instance_reducible, scoped instance] def additiveProgramCorrectionUnits
    {d b k e p d₀ b₀ k₀ e₀ p₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B k k₀] [Bound B e e₀] [Bound B p p₀] :=
  show Bound B (AdditiveProgram.correctionUnits d b k e p) _ from by
    unfold AdditiveProgram.correctionUnits
    infer_instance

@[instance_reducible, scoped instance] def additiveProgramFullUnits
    {d b m k e p d₀ b₀ m₀ k₀ e₀ p₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B m m₀] [Bound B k k₀] [Bound B e e₀] [Bound B p p₀] :=
  show Bound B (AdditiveProgram.fullUnits d b m k e p) _ from by
    unfold AdditiveProgram.fullUnits
    infer_instance

@[instance_reducible, scoped instance] def fibersPowerLimit
    {p d b g p₀ d₀ b₀ g₀ : ℕ}
    [Bound B p p₀] [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Fibers.powerLimit p d b g) _ from by
    unfold Fibers.powerLimit
    infer_instance

@[instance_reducible, scoped instance] def fibersLimit
    {p d b g p₀ d₀ b₀ g₀ : ℕ}
    [Bound B p p₀] [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Fibers.limit p d b g) _ from by
    unfold Fibers.limit
    infer_instance

@[instance_reducible, scoped instance] def fibersStageLimit
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Fibers.stageLimit d b) _ from by
    unfold Fibers.stageLimit
    infer_instance

end GI.FiniteAlgebra.Dispatch.Cost.Power
