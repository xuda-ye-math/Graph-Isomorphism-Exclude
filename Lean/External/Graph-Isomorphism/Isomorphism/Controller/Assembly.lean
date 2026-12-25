module

public import Isomorphism.Controller.Components
public import Isomorphism.Controller.Traversal

@[expose] public section

/-!
# From rooted comparisons to a graph controller

All preprocessing, control and assembly work outside the supplied
rooted block is bounded by a fixed degree-eight polynomial. Only the
two loops around the rooted block contribute to its exponent.
-/

namespace GI.Graph

open RAM RAM.GraphControl

namespace Greedy

theorem comparisonFee_split (A k n : ℕ) :
    comparisonFee A k n = comparisonFee 0 0 n + A*(n+2)^k * n^2 := by
  unfold comparisonFee tableFee cellFee trialFee
  ring

theorem comparisonFee_overhead (n : ℕ) : comparisonFee 0 0 n ≤ 4096*(n+2)^8 := by
  unfold comparisonFee tableFee cellFee trialFee checkFee commitFee combineFee
    blankFee verdictFee vectorFee fieldBodyFee emitFee selectFee replaceFee fetch
    sameFee unusedFee unassignedFee vectorAccessFee Gate.fieldFee Gate.allCost
    vectorBound Search.limit
  unfold tableFee
  ring_nf
  omega

theorem comparisonFee_le (A k n : ℕ) :
    comparisonFee A k n ≤ (4096+A)*(n+2)^max 8 (k+2) := by
  have pos : 0 < n+2 := by omega
  rw [comparisonFee_split,add_mul]
  apply Nat.add_le_add
  · exact (comparisonFee_overhead n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _)))
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_right pos (le_max_right _ _))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Greedy

namespace Controller

variable {ctx : Interface} {body : Block} {A k : ℕ}

/-- The concrete caller does not depend on the choice of labels or
generators returned by a compressed solver. -/
theorem components_of_rooted (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k) :
    OnComponents ctx (Greedy.compare body) (4096+A) (max 8 (k+2)) := by
  intro n G H r t _ hr ht ha f hf
  obtain ⟨s,answer,ok,out,work,qs,exec,cost,count,shape⟩ :=
    Greedy.compare_run hd solver hr ht ha hf
  exact ⟨s,work,qs,answer,exec,ok,out,count.trans (Greedy.budget_reference hr ht),shape,
    cost.trans (Greedy.comparisonFee_le A k n)⟩

/-- Use any fixed block for the rooted-pair problem with the stated
postcondition. The register bound reserves 0 through 30 for the caller. -/
def ofRooted (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k) : Controller ctx :=
  ofComponents (by omega) (components_of_rooted hd solver)

theorem ofRooted_prices (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k) :
    (ofRooted hd solver).A = 4865 + A ∧ (ofRooted hd solver).k = max 8 (k+2) := by
  unfold ofRooted
  obtain ⟨a,b⟩ := ofComponents_prices (by omega) (components_of_rooted hd solver)
  rw [a,b]
  omega

end Controller

end GI.Graph
