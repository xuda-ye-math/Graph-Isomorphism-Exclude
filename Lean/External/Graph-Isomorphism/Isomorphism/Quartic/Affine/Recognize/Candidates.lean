module

public import GIMachine.Quartic.Affine.Recognize.Arithmetic
public import GIMachine.Quartic.Affine.Recognize.Maximal
public import GIMachine.First.Affine.Chart.Locate.Candidates
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import Isomorphism.First.Quartic.Ordinary.Order.Width

@[expose] public section

/-!
# Alternating candidate descent without a subgroup oracle

The permutation order routine works for both the full group and its
chosen maximal subgroup. A binary comparison decides whether to pass
to the perfect residual. The terminal transversal is the one prescribed
by the alternating recognition procedure.
-/

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image GI.Tables.Fixed.Recognition GI.RAM.Quartic
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

theorem branchComputer : BranchComputer := by
  intro α Γ v _ s hs d hm hn hg hd ht
  let k := fun a => degree (v a).D (s a) (hs a) (hm a)
  have h := binary_order v s hn hg
  have m := binary_order v _ hn ht
  have hk : Num Γ (fun a => (k a).val) := by
    refine Branch.find_degree hd h (fun a => (k a).property.1)
      (fun a => (k a).property.2.1) ?_
    intro a
    rw [order_eq _ _ (hs a)]
    exact (k a).property.2.2
  apply (bit_not (Binary.le m (Branch.limit_word hk))).congr
  intro a
  rw [not_le]

theorem candidatesComputer : CandidatesComputer :=
  candidate_lists Subgroup.maximalComputer Subgroup.stableComputer branchComputer

end GI.RAM.First.Affine.Chart.Locate
