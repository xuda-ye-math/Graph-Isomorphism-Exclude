module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLive

@[expose] public section

/-!
# A product dialogue with no zero-dimensional recursive calls
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}

variable {R : Encoding p} {v : Instance p Y z} (s : Switch R v C)

variable (f : ∀ i, s.value i)

theorem Switch.screened_sum :
    ((s.screened.requests f).map s.dim).sum ≤ 2^s.bound * v.d := by
  rw [s.screened_calls]
  refine le_trans ?_ (s.total (Query.induced s.screen f))
  change _ ≤ ((s.plan.requests (Query.induced s.screen f)).map s.dim).sum
  induction s.plan.requests (Query.induced s.screen f) with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]
      exact Nat.add_le_add_left ih _
    exact ih.trans (Nat.le_add_left _ _)

def Switch.prune : Switch R v C where
  Job := s.Job
  next := s.next
  plan := s.screened
  bound := s.bound
  total := s.screened_sum
  small f i hi := by
    rw [s.screened_calls] at hi
    exact s.small _ i (List.mem_filter.mp hi).1

theorem Switch.pruned_positive (i : s.Job) (hi : i ∈ s.prune.plan.requests f) :
    0 < s.dim i := by
  change i ∈ s.screened.requests f at hi
  rw [s.screened_calls] at hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem Switch.pruned_count :
    (s.prune.plan.requests f).length ≤ 2^s.bound*v.d := by
  refine le_trans ?_ (s.screened_sum f)
  have he := List.sum_le_sum (l := s.prune.plan.requests f)
    (f := fun _ => 1) (g := s.dim) (fun i hi => s.pruned_positive f i hi)
  simpa only [prune,List.map_const',List.sum_replicate,smul_eq_mul,mul_one] using he

end Passive

end Mixed
end GI.LogSquared.Positions
end

