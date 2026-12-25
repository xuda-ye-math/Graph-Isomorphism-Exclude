module

public import GIReduce.LogSquared.Positions.TreeCutFrame

@[expose] public section

/-!
# Prime affine recursion with computed cuts, inherited coordinates and no affine oracle
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

open GI.LogSquared.Classical.Natural
variable {K Q : Type} [Group K] {R : Q → Type} {fee : Q → ℕ}
    (j : N.G →* K) (hj : Function.Injective j)

variable (leaf : Simple (ZMod p) K R fee 1) (l : List (Probe K))
    (sol : Group.IsSolvable (joint l))

def frameBelow (leaf : Simple (ZMod p) K R fee 1) (l : List (Probe K))
    (sol : Group.IsSolvable (joint l)) (n : ℕ) :
    ∀ {M : GI.Vector.Affine.Frame.{0,0} p P d} (y : Job M)
      (i : M.G →* K), Function.Injective i → M.dimension < n →
      Plan R fee y.solutions M.dimension := by
  induction n with
  | zero =>
    intro M y i hi lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro M y i hi lt
    by_cases h : 0 < M.dimension
    · cases M.select h with
      | inr hs => exact primeLeaf y i hi leaf l sol hs.down
      | inl B =>
        let up := ih (y.quotient B) i hi
          (lt_of_lt_of_le B.upper_lt (Nat.le_of_lt_succ lt))
        refine widen ?_ ((Nat.add_comm _ _).trans B.sum_eq).le
        refine sequence (y.projects B) up ?_
        intro c hc
        let down := ih (y.residual B c hc) (i.comp (listGroup c.generators).subtype)
          (hi.comp Subtype.val_injective) (lt_of_lt_of_le B.lower_lt (Nat.le_of_lt_succ lt))
        exact finish down (restoreFrame y B c hc)
    · exact zeroFrame y h

def frameRun : Plan R fee x.solutions (finrank (ZMod p) N.V) :=
  widen (frameBelow leaf l sol (N.dimension+1) x j hj (Nat.lt_succ_self _)) N.dimension_eq.le

end Cut

end Mixed
end GI.LogSquared.Positions
end

