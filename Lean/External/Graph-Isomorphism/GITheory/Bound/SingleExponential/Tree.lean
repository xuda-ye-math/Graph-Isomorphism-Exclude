module

public import GITheory.Bound.SingleExponential.Scale
public import GITheory.Bound.Enumeration.Tree

@[expose] public section

/-!
# The faithful recurrence with single-exponential local work

The threshold, candidate certificates and stack branching estimates
depend only on the short request scale. The total local price pays
one factor of the exponential for the complete tree.
-/

namespace GI.SingleExponential

open GI.Faithful

export GI.Enumeration (threshold_iff rejected_limit machine_branches)

theorem tree_cost {d a b e k : ℕ} {t : Tree}
    (h : t.Branches (requestScale d) a b) (hl : t.Local (workScale d ^ e) k) :
    t.cost ≤ SingleExponentialBudget 1 e (k + 1 + 4 * (2 * (a + b))) t.degree d := by
  rw [SingleExponentialBudget, Nat.one_mul, Nat.mul_comm e d, Nat.pow_mul]
  exact Tree.cost_le h hl

end GI.SingleExponential
