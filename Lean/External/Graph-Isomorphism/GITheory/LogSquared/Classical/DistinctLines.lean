module

public import GITheory.LogSquared.Classical.Compare

@[expose] public section

/-!
# Removing duplicates between different projective orbits
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable [DecidableEq V] (forms : List (Dual E V))

def uniqueLines : List V → List V
  | [] => []
  | x :: xs =>
    if xs.any (equalLine forms x) then uniqueLines xs else x :: uniqueLines xs

theorem unique_mem (xs : List V) : ∀ x ∈ uniqueLines forms xs, x ∈ xs := by
  induction xs with
  | nil => simp [uniqueLines]
  | cons x xs ih =>
    rw [uniqueLines]
    split
    · exact fun _ h => List.mem_cons_of_mem _ (ih _ h)
    intro y h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (ih y))

theorem unique_length (xs : List V) : (uniqueLines forms xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [uniqueLines,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.succ_le_succ ih

variable {forms}

def project (E : Type*) [Field E] [Module E V] (xs : List V) :=
  xs.map fun x => E ∙ x

theorem unique_project [DecidableEq (Submodule E V)] (hf : Spans E forms)
    (xs : List V) (hn : ∀ x ∈ xs, x ≠ 0) :
    project E (uniqueLines forms xs) = (project E xs).dedup := by
  induction xs with
  | nil => simp [project,uniqueLines]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn
    have he : xs.any (equalLine forms x) = true ↔ E ∙ x ∈ project E xs := by
      rw [List.any_eq_true,project,List.mem_map]
      exact ⟨fun ⟨y,hy,h⟩ => ⟨y,hy,((equalLine_iff hf hn.1 (hn.2 y hy)).mp h).symm⟩,
        fun ⟨y,hy,h⟩ => ⟨y,hy,(equalLine_iff hf hn.1 (hn.2 y hy)).mpr h.symm⟩⟩
    rw [uniqueLines,show project E (x :: xs) = (E ∙ x) :: project E xs from rfl,List.dedup_cons]
    split
    next h => rw [ite_eq_left (he.mp h)]; exact ih hn.2
    next h =>
      rw [ite_eq_right (mt he.mpr h)]
      exact congrArg (_ :: ·) (ih hn.2)

end GI.LogSquared.Classical.Twist.Data
