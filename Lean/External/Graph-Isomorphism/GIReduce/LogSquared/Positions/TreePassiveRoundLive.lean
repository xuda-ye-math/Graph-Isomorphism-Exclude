module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScan

@[expose] public section

/-!
# Resolve zero-dimensional change requests locally and record each occurrence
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

abbrev Switch.dim (i : s.Job) := (s.next i).child.d
abbrev Switch.value (i : s.Job) := (s.next i).child.Output

def Switch.screen (i : s.Job) : Query s.value (s.value i) :=
  if h : 0 < s.dim i then .ask i .done
  else
    let u := (s.next i).child
    .charge 1 (.done (u.q.restore (u.nullAnswer (Nat.eq_zero_of_not_pos h)).result))

def Switch.screened := s.plan.substitute s.screen

variable (f : ∀ i, s.value i)

theorem Switch.screened_calls :
    s.screened.requests f =
      (s.plan.requests (Query.induced s.screen f)).filter (fun i => decide (0 < s.dim i)) := by
  rw [screened,Query.requests_substitute]
  induction s.plan.requests (Query.induced s.screen f) with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    by_cases h : 0 < s.dim i
    · simp only [screen,dite_eq_left h,Query.requests,decide_eq_true h,ite_true,
        List.cons_append,List.nil_append]
    · simp only [screen,dite_eq_right h,Query.requests,decide_eq_false h,Bool.false_eq_true,
        ite_false,List.nil_append]

theorem Switch.screened_cost :
    s.screened.localCost f =
      s.plan.localCost (Query.induced s.screen f) +
      ((s.plan.requests (Query.induced s.screen f)).map
        fun i => if 0 < s.dim i then 0 else 1).sum := by
  rw [screened,Query.localCost_substitute]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases h : 0 < s.dim i <;> simp [screen,h,Query.localCost]

end Passive

end Mixed
end GI.LogSquared.Positions
end

