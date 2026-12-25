module

public import GIReduce.Graph.Controller.Readback

@[expose] public section

/-!
# The test guarding a rooted call

Only one source per component enters the filter. Candidate roots must
match the order and peak, the source component must still be free, and
the target label must not occur in the current assignment vector.
-/

namespace GI.Graph.Greedy

open Search

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}

def eligible (r t : Rows n) (v : Fin n → ℕ) (a b : Fin n) : Bool :=
  leader r a &&
    (decide (componentSize r a = componentSize t b) &&
      (decide (score r a = score t b) &&
        (decide (v a = 0) && decide (∀ i, v i ≠ b.val+1))))

def overlay (v w : Fin n → ℕ) (i : Fin n) : ℕ := if w i = 0 then v i else w i

theorem eligible_iff (p : Matching G H) (a b : Fin n) :
    eligible r t p.fieldsOf a b = true ↔
      leader r a = true ∧ componentSize r a = componentSize t b ∧
      score r a = score t b ∧ p.Free (G.connectedComponentMk a) ∧
      p.Unused (H.connectedComponentMk b) := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, p.free_iff, p.unused_iff]

def grant (r t : Rows n) (a b : Fin n) : ℕ :=
  if leader r a && decide (componentSize r a = componentSize t b)
    then 3 * componentSize r a else 0

theorem grant_eq (a b : Fin n) (ha : leader r a = true)
    (eq : componentSize r a = componentSize t b) :
    grant r t a b = 3 * componentSize r a := by simp [grant,ha,eq]

end GI.Graph.Greedy
