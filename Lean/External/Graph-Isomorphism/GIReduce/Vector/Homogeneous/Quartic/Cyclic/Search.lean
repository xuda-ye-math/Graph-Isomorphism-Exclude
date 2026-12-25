module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Cost
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.DenominatorPrice

@[expose] public section

/-!
# The complete relative cyclic-or-split search

The charged input includes the root list before compression. The output
of the actual computation is 'findCore', including the full preimage of
the cyclic generator subgroup on a terminal branch.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic GI.Bound

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def corePrice : Monomial := denominatorFullPrice.plus walkPrice

def findCoreCost : ℕ := (A.readCost + A.denominatorCost) + A.coreWalkCost

theorem findCore_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.findCoreCost ≤ corePrice.eval (workScale d) n :=
  (Nat.add_le_add (A.denominator_full_priced hd hn hr) (A.coreWalk_priced hd hn hr)).trans
    (Monomial.plus_eval _ _ (work_pos d) ((by decide : 2 ≤ 16).trans hn.large))

end GI.Vector.Homogeneous.Relative
