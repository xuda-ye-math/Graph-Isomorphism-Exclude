module

public import GIReduce.LogSquared.Positions.TreePassiveDetails

@[expose] public section

/-!
# A single pass appends each subtrace and retains the recorded local fees
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

structure Journal (E : Type 1) (α : Type) where
  value : α
  events : List E
  fee : ℕ

variable {E : Type 1} {J α : Type} {R : J → Type} (f : ∀ j, Journal E (R j))

def walk : Query R α → Journal E α
  | .done x => ⟨x,[],0⟩
  | .charge n q =>
      let a := walk q
      ⟨a.value,a.events,n + a.fee⟩
  | .ask j k =>
      let a := f j
      let b := walk (k a.value)
      ⟨b.value,a.events ++ b.events,a.fee + b.fee⟩

theorem walk_value (q : Query R α) :
    (walk f q).value = q.run (fun j => (f j).value) := by
  induction q with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask j k ih => exact ih (f j).value

theorem walk_events (q : Query R α) :
    (walk f q).events = (q.requests (fun j => (f j).value)).flatMap (fun j => (f j).events) := by
  induction q with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask j k ih => exact congrArg ((f j).events ++ ·) (ih (f j).value)

theorem walk_fee (q : Query R α) :
    (walk f q).fee = q.localCost (fun j => (f j).value) +
      ((q.requests (fun j => (f j).value)).map fun j => (f j).fee).sum := by
  induction q with
  | done => rfl
  | charge n q ih => simp only [walk,Query.localCost,Query.requests,ih,Nat.add_assoc]
  | ask j k ih =>
    simp only [walk,Query.localCost,Query.requests,List.map_cons,List.sum_cons,ih]
    omega

end Passive

end Mixed
end GI.LogSquared.Positions
end

