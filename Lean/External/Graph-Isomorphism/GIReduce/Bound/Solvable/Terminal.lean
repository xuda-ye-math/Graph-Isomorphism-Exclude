module

public import GIReduce.Bound.Solvable.Cost

@[expose] public section

/-!
# Unconditional projections over solvable local quotients

The chain reaches the full denominator in this case. The remaining
local quotient has order one, so the final listing only handles the
outer permutations. Neither a bound on the logarithm of the local
order nor solvability of the permutation cover is needed.
-/

namespace GI.Faithful.TopQuestion

open GI.Bound GI.Faithful.Layer

variable {d N : ℕ} (t : TopQuestion d)

theorem trivial_end (N : ℕ) (hs : Group.IsSolvable t.J.cover.denote) :
    (t.quotientTask N).J.order = 1 := by
  rw [TopBase.order_eq]
  change Nat.card (t.J.cover.group ⧸ (t.chain N).last.group) = 1
  rw [← Subgroup.index_eq_card,(t.chain N).complete hs,Subgroup.index_top]

theorem solvable_anchors (N : ℕ) (hs : Group.IsSolvable t.J.cover.denote) :
    (t.quotientTask N).anchors.points.length = t.points + t.q := by
  rw [space_length,space_card,t.trivial_end N hs,mul_one]
  rfl

variable (h : t.measure ≤ N)

include h in
theorem solvable_listed (hs : Group.IsSolvable t.J.cover.denote) :
    (t.quotientTask N).tryTerminal (N^26) = some (t.quotientTask N).listed := by
  rw [tryTerminal,ite_eq_left]
  rw [t.trivial_end N hs]
  exact (by decide : 1 ≤ 16).trans (Layer.min t h)

def solveSolvable (N : ℕ) (_ : Group.IsSolvable t.J.cover.denote) (e : ℕ) : t.Reply × ℕ :=
  let hr := (t.quotientTask N).listed_good.1
  (t.finishPairs (t.back hr).result.data,t.linearFee hr e)

include h in
theorem solvable_solution (hs : Group.IsSolvable t.J.cover.denote) (e : ℕ) :
    t.Good (t.solveSolvable N hs e).1 ∧
    (t.solveSolvable N hs e).2 ≤ (Layer.charge (actionRate e)).eval (Scales.mk d).F N :=
  ⟨t.back_good (t.quotientTask N).listed_good.1,t.linear_price h _ e⟩

theorem visits_q : t.visits ≤ 2^(6*t.q) := by
  let _ := t.J.eqDenote
  let _ := t.J.enumeration
  exact (Position.Equalizer.visits t.anchors (Positions.numbers _) t.pair).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Fintype.card_fin _).le))

theorem listed_return_visits (N : ℕ) :
    (t.quotientTask N).terminalVisits (N^26) +
      (t.back (t.quotientTask N).listed_good.1).result.data.visits ≤
      (t.J.degree^2 + 2) * 2^(6*t.q) := by
  have hm : (t.quotientTask N).visits ≤ 2^(6*t.q) :=
    (t.quotientTask N).visits_q
  have ht : (t.quotientTask N).terminalVisits (N^26) ≤ 2^(6*t.q) := by
    unfold terminalVisits
    split
    · exact hm
    exact Nat.zero_le _
  rw [Nat.succ_mul,add_comm]
  exact Nat.add_le_add ((t.back_visits _).trans
    (Nat.mul_le_mul_right _ (t.chain N).levels_bound)) ht

end GI.Faithful.TopQuestion
