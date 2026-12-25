module

public import GIReduce.LogSquared.Positions.TreePassiveReindex

@[expose] public section

/-!
# Restrict a dialogue to requests carrying a descent proof
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
variable {J α : Type} {R : J → Type} (P : J → Prop) [DecidablePred P]

def guarded : Query R α → Query (fun j : Subtype P => R j.val) (Option α)
  | .done a => .done (some a)
  | .charge n q => .charge n (guarded q)
  | .ask j k => if h : P j then .ask ⟨j,h⟩ fun r => guarded (k r) else .done none

variable (ok : ∀ j, Nonempty (R j)) (r : ∀ j : Subtype P, R j.val)

/-- A total function used only in the proof. No off-path answer is requested. -/
def padReplies (j : J) : R j :=
  if h : P j then r ⟨j,h⟩ else Classical.choice (ok j)

theorem guarded_spec (q : Query R α)
    (h : ∀ j ∈ q.requests (padReplies P ok r), P j) :
    (guarded P q).run r = some (q.run (padReplies P ok r)) ∧
    ((guarded P q).requests r).map Subtype.val = q.requests (padReplies P ok r) ∧
    (guarded P q).localCost r = q.localCost (padReplies P ok r) := by
  induction q with
  | done a => exact ⟨rfl,rfl,rfl⟩
  | charge n q ih =>
    obtain ⟨ha,hb,hc⟩ := ih h
    exact ⟨ha,hb,congrArg (n + ·) hc⟩
  | ask j k ih =>
    simp only [Query.requests,List.forall_mem_cons] at h
    have eq : padReplies P ok r j = r ⟨j,h.1⟩ := by simp [padReplies,h.1]
    obtain ⟨ha,hb,hc⟩ := ih (padReplies P ok r j) h.2
    rw [eq] at ha hb hc
    simp only [guarded,dite_eq_left h.1,Query.run,Query.requests,Query.localCost,List.map_cons,
      eq,ha,hb,hc,and_self]

end Passive

end Mixed
end GI.LogSquared.Positions
end

