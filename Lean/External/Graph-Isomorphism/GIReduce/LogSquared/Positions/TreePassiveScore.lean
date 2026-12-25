module

public import GIReduce.LogSquared.Positions.TreePassiveLastSweep

@[expose] public section

/-!
# Square cost survives deletion of positions without changing the coefficient field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {z z' : Limits} (P : Panel z)

def Panel.term (i : P.I) :=
  let n := finrank (P.L.E i) (P.L.V i)
  n * (n * Nat.clog 2 (Nat.card (P.L.E i)))

def Panel.score := ∑ i, P.term i

theorem Panel.score_le (B : Finset P.I) : (P.without B).score ≤ P.score := by
  change (∑ i, rest B (P.term) i) ≤ ∑ i, P.term i
  rw [rest_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem Panel.entry {W : ℕ} (hs : (∑ i, finrank (P.L.E i) (P.L.V i) *
    Nat.clog 2 (Nat.card (P.L.E i))) ≤ W) : P.score ≤ z.r*W := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  have hf : 0 < Nat.clog 2 (Nat.card (P.L.E i)) :=
    Nat.clog_pos (by decide) Finite.one_lt_card
  exact (Nat.le_mul_of_pos_right _ hf).trans (P.width i)

variable {p : ℕ} [Fact p.Prime] {Y : Type} (v : Instance p Y z)

theorem Instance.score_eq : (named v.P.L v.q.incl).squareCost = v.P.score := rfl

variable [Fintype Y] [DecidableEq Y] (D : Setup v)

theorem Setup.score_le (j : (D.front v).Job) :
    (D.next v j).P.score ≤ v.P.score :=
  v.P.score_le j.1

end Passive

end Mixed
end GI.LogSquared.Positions
end

