module

public import GIReduce.Algebra.Finite.Cost.Power.Preimage
public import GIReduce.Algebra.Finite.Cost.Power.Rows
public import GIReduce.Algebra.Finite.Cost.Assembly.Effective

@[expose] public section

set_option backward.proofsInPublic true

/-!
# Power bounds for selection, partitions and output compression
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

variable {B : Base}

@[instance_reducible, scoped instance] def selectorCentralUnits
    {d b g k d₀ b₀ g₀ k₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] [Bound B k k₀] :=
  show Bound B (Selector.centralUnits d b g k) _ from by
    unfold Selector.centralUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorTermUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.termUnits d b) _ from by
    unfold Selector.termUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorTestUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.testUnits d b) _ from by
    unfold Selector.testUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorLayerUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.layerUnits d b) _ from by
    unfold Selector.layerUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorRepsUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.repsUnits d b) _ from by
    unfold Selector.repsUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorCandidateUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.candidateUnits d b g) _ from by
    unfold Selector.candidateUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorRosterUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.rosterUnits d b g) _ from by
    unfold Selector.rosterUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorSubsetUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.subsetUnits d b) _ from by
    unfold Selector.subsetUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorCompareUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.compareUnits d b) _ from by
    unfold Selector.compareUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorLeastUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.leastUnits d b) _ from by
    unfold Selector.leastUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorChiefUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.chiefUnits d b g) _ from by
    unfold Selector.chiefUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorBranchUnits
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (Selector.branchUnits d b) _ from by
    unfold Selector.branchUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorAfterUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.afterUnits d b g) _ from by
    unfold Selector.afterUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorFieldUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.fieldUnits d b g) _ from by
    unfold Selector.fieldUnits
    infer_instance

@[instance_reducible, scoped instance] def selectorCap
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (Selector.cap b) _ from by
    unfold Selector.cap
    infer_instance

@[instance_reducible, scoped instance] def selectorBranchLimit
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Selector.branchLimit d b g) _ from by
    unfold Selector.branchLimit
    infer_instance

@[instance_reducible, scoped instance] def selectorPhase
    {d b g z d₀ b₀ g₀ z₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] [Bound B z z₀] :=
  show Bound B (Selector.phase d b g z) _ from by
    unfold Selector.phase
    infer_instance

@[instance_reducible, scoped instance] def rangesReduceUnits
    {b k b₀ k₀ : ℕ}
    [Bound B b b₀] [Bound B k k₀] :=
  show Bound B (Ranges.reduceUnits b k) _ from by
    unfold Ranges.reduceUnits
    infer_instance

@[instance_reducible, scoped instance] def rangesRangeLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (Ranges.rangeLimit b) _ from by
    unfold Ranges.rangeLimit
    infer_instance

@[instance_reducible, scoped instance] def rangesCyclicLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (Ranges.cyclicLimit b) _ from by
    unfold Ranges.cyclicLimit
    infer_instance

@[instance_reducible, scoped instance] def partitionTestUnits
    {b g k b₀ g₀ k₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] [Bound B k k₀] :=
  show Bound B (Partition.testUnits b g k) _ from by
    unfold Partition.testUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionPassUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.passUnits b g) _ from by
    unfold Partition.passUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionCloseUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.closeUnits b g) _ from by
    unfold Partition.closeUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionUniverseUnits
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (Partition.universeUnits b) _ from by
    unfold Partition.universeUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionTrialUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.trialUnits b g) _ from by
    unfold Partition.trialUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionMergeUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.mergeUnits b g) _ from by
    unfold Partition.mergeUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.units b g) _ from by
    unfold Partition.units
    infer_instance

@[instance_reducible, scoped instance] def partitionReachUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.reachUnits b g) _ from by
    unfold Partition.reachUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionTransitiveUnits
    {b g b₀ g₀ : ℕ}
    [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.transitiveUnits b g) _ from by
    unfold Partition.transitiveUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionKernelUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.kernelUnits d b g) _ from by
    unfold Partition.kernelUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionBlockLimit
    {b b₀ : ℕ}
    [Bound B b b₀] :=
  show Bound B (Partition.blockLimit b) _ from by
    unfold Partition.blockLimit
    infer_instance

@[instance_reducible, scoped instance] def partitionBlockUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.blockUnits d b g) _ from by
    unfold Partition.blockUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionLabelUnits
    {d b g d₀ b₀ g₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Partition.labelUnits d b g) _ from by
    unfold Partition.labelUnits
    infer_instance

@[instance_reducible, scoped instance] def partitionPhase
    {d b g z d₀ b₀ g₀ z₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] [Bound B z z₀] :=
  show Bound B (Partition.phase d b g z) _ from by
    unfold Partition.phase
    infer_instance

@[instance_reducible, scoped instance] def assemblyBranchUnits
    {d b m d₀ b₀ m₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B m m₀] :=
  show Bound B (Assembly.branchUnits d b m) _ from by
    unfold Assembly.branchUnits
    infer_instance

@[instance_reducible, scoped instance] def assemblyPairSize
    {p d b m p₀ d₀ b₀ m₀ : ℕ}
    [Bound B p p₀] [Bound B d d₀] [Bound B b b₀] [Bound B m m₀] :=
  show Bound B (Assembly.pairSize p d b m) _ from by
    unfold Assembly.pairSize
    infer_instance

@[instance_reducible, scoped instance] def assemblyMaxSize
    {p d b m p₀ d₀ b₀ m₀ : ℕ}
    [Bound B p p₀] [Bound B d d₀] [Bound B b b₀] [Bound B m m₀] :=
  show Bound B (Assembly.maxSize p d b m) _ from by
    unfold Assembly.maxSize
    infer_instance

@[instance_reducible, scoped instance] def assemblyLimit
    {p d b g p₀ d₀ b₀ g₀ : ℕ}
    [Bound B p p₀] [Bound B d d₀] [Bound B b b₀] [Bound B g g₀] :=
  show Bound B (Assembly.limit p d b g) _ from by
    unfold Assembly.limit
    infer_instance

end GI.FiniteAlgebra.Dispatch.Cost.Power
