module

public import GIReduce.LogSquared.Positions.TreePassiveNormalize

@[expose] public section

/-!
# Compare a restricted walk to any extension agreeing on reached requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

variable {E : Type 1} {J α : Type} {R : J → Type} (P : J → Prop) [DecidablePred P]
    (f : ∀ j, Journal E (R j)) (g : ∀ j : Subtype P, Journal E (R j.val))

def Journal.wrap (r : Journal E α) : Journal E (Option α) :=
  ⟨some r.value,r.events,r.fee⟩

theorem walk_guard (q : Query R α)
    (h : ∀ j ∈ q.requests (fun j => (f j).value), P j)
    (he : ∀ j : Subtype P, g j = f j.val) :
    walk g (guarded P q) = (walk f q).wrap := by
  induction q with
  | done => rfl
  | charge n q ih =>
    rw [guarded,walk,ih h]
    rfl
  | ask j k ih =>
    simp only [Query.requests,List.forall_mem_cons] at h
    rw [guarded,dite_eq_left h.1,walk,he,ih (f j).value h.2]
    rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

