module

public import GIReduce.Algebra.Finite.Cost.Power.Base
public import GIReduce.Algebra.Finite.Cost.Permutation.Small
public import GIReduce.Algebra.Finite.Cost.Permutation.Derived
public import GIReduce.Algebra.Finite.Cost.Permutation.Paired

@[expose] public section

set_option backward.proofsInPublic true

/-!
# Power bounds for permutation chains and coset routines
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

variable {B : Base}

@[instance_reducible, scoped instance] def permutationProgramOrbitRound
    {d a d₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.orbitRound d a) _ from by
    unfold PermutationProgram.orbitRound
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramOrbitUnits
    {d a d₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.orbitUnits d a) _ from by
    unfold PermutationProgram.orbitUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramRepUnits
    {d d₀ : ℕ}
    [Bound B d d₀] :=
  show Bound B (PermutationProgram.repUnits d) _ from by
    unfold PermutationProgram.repUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramResidualUnits
    {d d₀ : ℕ}
    [Bound B d d₀] :=
  show Bound B (PermutationProgram.residualUnits d) _ from by
    unfold PermutationProgram.residualUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramStabUnits
    {d a d₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.stabUnits d a) _ from by
    unfold PermutationProgram.stabUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramLowerUnits
    {d a d₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.lowerUnits d a) _ from by
    unfold PermutationProgram.lowerUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramLevelUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.levelUnits d b a) _ from by
    unfold PermutationProgram.levelUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramRepairUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.repairUnits d b a) _ from by
    unfold PermutationProgram.repairUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramReserve
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.reserve d b a) _ from by
    unfold PermutationProgram.reserve
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramStrongUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.strongUnits d b a) _ from by
    unfold PermutationProgram.strongUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramStripRate
    {d a d₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.stripRate d a) _ from by
    unfold PermutationProgram.stripRate
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramMemberUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.memberUnits d b a) _ from by
    unfold PermutationProgram.memberUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramPointwiseUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.pointwiseUnits d b a) _ from by
    unfold PermutationProgram.pointwiseUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramRecoverUnits
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.recoverUnits d b a) _ from by
    unfold PermutationProgram.recoverUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramCompressionRate
    {d b d₀ b₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] :=
  show Bound B (PermutationProgram.compressionRate d b) _ from by
    unfold PermutationProgram.compressionRate
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramConjugateUnits
    {a k a₀ k₀ : ℕ}
    [Bound B a a₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.conjugateUnits a k) _ from by
    unfold PermutationProgram.conjugateUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramNormalRate
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.normalRate d b a) _ from by
    unfold PermutationProgram.normalRate
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramNormalUnits
    {d b a k d₀ b₀ a₀ k₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.normalUnits d b a k) _ from by
    unfold PermutationProgram.normalUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramDerivedRate
    {d b a d₀ b₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.derivedRate d b a) _ from by
    unfold PermutationProgram.derivedRate
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramDerivedUnits
    {d b a i d₀ b₀ a₀ i₀ : ℕ}
    [Bound B d d₀] [Bound B b b₀] [Bound B a a₀] [Bound B i i₀] :=
  show Bound B (PermutationProgram.derivedUnits d b a i) _ from by
    unfold PermutationProgram.derivedUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramPairedUnits
    {d e b c a d₀ e₀ b₀ c₀ a₀ : ℕ}
    [Bound B d d₀] [Bound B e e₀] [Bound B b b₀] [Bound B c c₀] [Bound B a a₀] :=
  show Bound B (PermutationProgram.pairedUnits d e b c a) _ from by
    unfold PermutationProgram.pairedUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramCompareUnits
    {k k₀ : ℕ}
    [Bound B k k₀] :=
  show Bound B (PermutationProgram.compareUnits k) _ from by
    unfold PermutationProgram.compareUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramPruneUnits
    {n k n₀ k₀ : ℕ}
    [Bound B n n₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.pruneUnits n k) _ from by
    unfold PermutationProgram.pruneUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramLocateUnits
    {c k c₀ k₀ : ℕ}
    [Bound B c c₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.locateUnits c k) _ from by
    unfold PermutationProgram.locateUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramMoreUnits
    {a c k a₀ c₀ k₀ : ℕ}
    [Bound B a a₀] [Bound B c c₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.moreUnits a c k) _ from by
    unfold PermutationProgram.moreUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramTransversalUnits
    {a c k a₀ c₀ k₀ : ℕ}
    [Bound B a a₀] [Bound B c c₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.transversalUnits a c k) _ from by
    unfold PermutationProgram.transversalUnits
    infer_instance

@[instance_reducible, scoped instance] def permutationProgramSmallUnits
    {a c k a₀ c₀ k₀ : ℕ}
    [Bound B a a₀] [Bound B c c₀] [Bound B k k₀] :=
  show Bound B (PermutationProgram.smallUnits a c k) _ from by
    unfold PermutationProgram.smallUnits
    infer_instance

end GI.FiniteAlgebra.Dispatch.Cost.Power
