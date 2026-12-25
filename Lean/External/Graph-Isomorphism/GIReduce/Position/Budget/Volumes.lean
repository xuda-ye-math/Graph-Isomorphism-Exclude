module

public import GIReduce.Position.Budget.Trace
public import GIReduce.Position.Batches.Branches

@[expose] public section

/-!
# Select the recursive requests from a mixed vector trace
-/

namespace GI.Position.Batches.Stages

variable {A B C D : Type*}

def vectorPick (q : A ⊕ B ⊕ C ⊕ D) : Option B := q.getRight?.bind Sum.getLeft?

def pairPick (q : A ⊕ B ⊕ C ⊕ D) : Option (C ⊕ D) := q.getRight?.bind Sum.getRight?

theorem recursive_selected (l : List (B ⊕ C ⊕ D)) :
    (l.filterMap Sum.getLeft?).length = (l.filter recursive).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [List.filterMap_cons,List.filter_cons,recursive,ih] at *

theorem nonrecursive_selected (l : List (B ⊕ C ⊕ D)) :
    (l.filterMap Sum.getRight?).length = (l.filter (fun z => !recursive z)).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [List.filterMap_cons,recursive,ih] at *

theorem request_partition (l : List (A ⊕ B ⊕ C ⊕ D)) :
    l.length = (l.filterMap Sum.getLeft?).length + (l.filterMap vectorPick).length +
      (l.filterMap pairPick).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with _|(_|_) <;> simp [List.filterMap_cons,vectorPick,pairPick] at * <;> omega

theorem partition_bounds {l : List (A ⊕ B ⊕ C ⊕ D)} {a b c : ℕ}
    (h : (l.filterMap Sum.getLeft?).length ≤ a ∧
      ((l.filterMap Sum.getRight?).filter recursive).length ≤ b ∧
      ((l.filterMap Sum.getRight?).filter (fun z => !recursive z)).length ≤ c) :
    (l.filterMap Sum.getLeft?).length ≤ a ∧ (l.filterMap vectorPick).length ≤ b ∧
      (l.filterMap pairPick).length ≤ c := by
  rw [← recursive_selected,← nonrecursive_selected,List.filterMap_filterMap,List.filterMap_filterMap] at h
  exact h

variable {L Q W : Type*} [Group L] {Reply : Q → Type*}
    (qs : List (GeneratorCoset L))
    (solve : GeneratorCoset L → Query Reply (Option (GeneratorCoset L)))
    (service : ∀ q, Reply q)

theorem assemble_selected (pick : Q → Option W) {m k : ℕ} (hl : qs.length ≤ m)
    (h : ∀ q, (((solve q).requests service).filterMap pick).length ≤ k) :
    (((assemble qs solve).requests service).filterMap pick).length ≤ m*k := by
  rw [assemble_requests,List.filterMap_flatMap]
  exact (Query.flatMap_length_le _ _ _ (fun q _ => h q)).trans (Nat.mul_le_mul_right _ hl)

end GI.Position.Batches.Stages
