module

public import GIMachine.First.Labels.Transform
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# Framed ordered batches

Each member occurrence is represented separately, including identical
jobs and empty words. Removing a frame does not require knowing the
number of remaining jobs.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Formula Labels

variable {I : Type} (w : I → Bits) (l : List I)

def frames := l.flatMap fun i => Driver.frame (w i)

theorem frame_eq (x y : Bits) : Driver.frame x ++ y = pair x y := by
  rw [Driver.frame_word]
  rfl

theorem frames_cons (i : I) : frames w (i::l) = pair (w i) (frames w l) := by
  rw [frames,List.flatMap_cons,frame_eq]
  rfl

theorem frames_append (k : List I) : frames w (l ++ k) = frames w l ++ frames w k :=
  List.flatMap_append

theorem frames_count : l.length ≤ (frames w l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons,frames_cons,pair_length]; omega

theorem frames_positive : 0 < (frames w l).length ↔ 0 < l.length := by
  cases l with
  | nil => simp [frames]
  | cons a l => rw [frames_cons,pair_length,List.length_cons]; omega

theorem frames_member (i : I) (hi : i ∈ l) : (w i).length ≤ (frames w l).length := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  rw [frames_append,frames_cons,List.length_append,pair_length]
  omega

theorem frames_drop (i : ℕ) : (frames w (l.drop i)).length ≤ (frames w l).length := by
  have h := frames_append w (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  rw [h, List.length_append]
  exact Nat.le_add_left ..

theorem frames_bound (n : ℕ) (h : ∀ i ∈ l, (w i).length ≤ n) :
    (frames w l).length ≤ l.length * (2*n+1) := by
  apply Query.flatMap_length_le
  intro i hi
  rw [Driver.frame_length]
  have := h i hi
  omega

variable {α : Type} {Γ : Context α} {a x r y : α → Bits}

theorem send (h : Word Γ (fun i => pair (a i) (pair (x i) (r i)))) :
    Word Γ (fun i => pair (pair (a i) (r i)) (x i)) := by
  have p := readPair h
  have q := readPair p.2
  exact writePair (writePair p.1 q.2) q.1

theorem receive (h : Word Γ (fun i => pair (pair (a i) (r i)) (y i))) :
    Word Γ (fun i => pair (a i ++ Driver.frame (y i)) (r i)) := by
  have p := readPair h
  have q := readPair p.1
  exact writePair (q.1.append (Listed.Pack.frame_word p.2)) q.2

end GI.RAM.First.Quartic.LabelStack
