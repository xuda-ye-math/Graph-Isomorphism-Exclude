module

public import GIReduce.LogSquared.Positions.TreeDualImageStep

@[expose] public section

/-!
# Solve direct endpoints using the split lifts before stacking
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
open Blocks.Sections
variable {F V G K L : Type} [Field F] [AddCommGroup V] [Module F V]
    [Group G] [Group K] [Group L] (f : K →* L) {n : ℕ}
    {Q : Type} {R : Q → Type} {fee : Q → ℕ} {e : ℕ}
    (ι : G →* K) (hi : Function.Injective ι)
    (U : Blocks.Sections.Cover F F G V)
    (h : SplitAction (Cut.projective U) (f.comp ι) n)
open Cut
variable [Finite G] [FiniteDimensional F V]

def splitBelow (splitter : Cut.Splitter F) (scalar : Cut.Scalar f F R fee e)
    (aff : Cut.Affine F K R fee e) (m : ℕ) : SplitSmaller F f n R fee e m := by
  induction m with
  | zero =>
    intro H W _ _ _ _ _ j hj lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ m ih =>
    intro H W _ _ _ _ _ j hj lt T A D hs
    cases splitter T with
    | inl h =>
      exact scalar j hj T h.down (scalar_before_stack f j T hs h.down) A D
    | inr b =>
      refine split_step f j hj T hs b.stable b.nonzero b.proper A D ?_ aff
      intro B Z _ _ _ _ _ i hi less
      exact ih i hi (lt_of_lt_of_le less (Nat.le_of_lt_succ lt))

variable (splitter : Cut.Splitter F) (scalar : Cut.Scalar f F R fee e)
    (aff : Cut.Affine F K R fee e)

include hi h in
def splitOrdinary (X Y : Submodule F V) :
    Cut.Plan R fee (Cut.labels U X Y) (Cut.charge e X) :=
  splitBelow f splitter scalar aff (finrank F V + 1) ι hi (Nat.lt_succ_self _) U X Y h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

