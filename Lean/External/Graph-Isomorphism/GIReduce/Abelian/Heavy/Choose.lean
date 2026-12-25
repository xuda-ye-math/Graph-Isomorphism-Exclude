module

public import GIReduce.Abelian.Heavy.Series

@[expose] public section

/-!
# The unique possible row

The sum of any two different rows is at most the total. Hence the
numerical test identifies at most one row, before the first call to
the descent routine. The routine needs to run only on that row.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Height GI.Service GI.Vector.Affine.Search Subgroup Function

private theorem single_le {α : Type} (w : α → ℕ) {l : List α} {x : α}
    (h : x ∈ l) : w x ≤ (l.map w).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem pair_le {α : Type} (w : α → ℕ) {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : w x + w y ≤ (l.map w).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Nat.add_le_add_left (single_le w ((List.mem_cons.mp hy).resolve_left (Ne.symm hne))) _
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [add_comm (w x)]
      exact Nat.add_le_add_left (single_le w hxt) _
    · exact (ih hxt hy).trans (Nat.le_add_left _ _)

theorem find_heavy {α : Type} (w : α → ℕ) {l : List α} {x : α}
    (hx : x ∈ l) (h : 2 * (l.map w).sum < 3 * w x) :
    (l.find? fun y => decide (2 * (l.map w).sum < 3 * w y)) = some x := by
  cases he : l.find? (fun y => decide (2 * (l.map w).sum < 3 * w y)) with
  | none => exact (List.find?_eq_none.mp he x hx (decide_eq_true h)).elim
  | some y =>
    have hy := List.mem_of_find?_eq_some he
    have h' := List.find?_some he
    simp only [decide_eq_true_eq] at h'
    have hxy : x = y := by
      by_contra hn
      have := pair_le w hx hy hn
      omega
    rw [hxy]

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (A : Node G (Fintype.card X))

def choose : Option (Row A) :=
  let l := (Series.build D s hs A).rows
  let z := (l.map (Row.weight D)).sum
  l.find? fun r => decide (2 * z < 3 * r.weight D)

variable {π : G →* K} (onto : Surjective π) (ker : π.ker = A.group)
include onto ker

theorem choose_heavy [Finite G] {r : Row A} (he : choose D s hs A = some r) :
    2 * mass K < 3 * mass (ChiefStep.sectionGroup r.lower.group r.upper.group) := by
  have : Finite G := Finite.of_injective _ D.faithful
  unfold choose at he
  have h := List.find?_some he
  change decide (2 * total D s hs A < 3 * r.weight D) = true at h
  rw [decide_eq_true_eq] at h
  rwa [total_eq D s hs A onto ker,Row.weight,charge_eq] at h

theorem choose_complete {E : Subgroup K} [E.Normal] (accept : Accept E) :
    ∃ r : Row A, choose D s hs A = some r ∧
      Pass A.group r.lower.group r.upper.group (E.comap π) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hn : ¬ E.comap π ≤ A.group := by
    intro h
    exact accept.nontrivial ((map_comap_eq_self_of_surjective onto E).symm.trans
      ((Subgroup.map_eq_bot_iff _).mpr (h.trans ker.ge)))
  obtain ⟨r,hr,enter,outside⟩ := (Series.build D s hs A).covers _ hn
  obtain ⟨pass,big⟩ := r.kind.complete onto ker r.above accept enter outside
  refine ⟨r,find_heavy (Row.weight D) hr ?_,pass⟩
  change 2 * total D s hs A < 3 * r.weight D
  rwa [total_eq D s hs A onto ker,Row.weight,charge_eq]

end GI.Abelian.Heavy.Compute
