module

public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Pointwise stabilizers and operation counts

After the chain has stabilized, filtering the strong generators by the
chosen prefix computes the entire pointwise stabilizer. The count below
bounds all Schreier candidates across all rebuilds. Individual bit charges
for evaluating permutations remain separate.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
  {xs : List X} {s : List G}

theorem rebuild_done (fuel : ℕ) (hb : IsBase ρ xs (listGroup s))
    (hf : xs.length * Fintype.card X < mass ρ xs s + fuel) :
    repair ρ xs (rebuild ρ xs fuel s) = none := by
  induction fuel generalizing s with
  | zero => exact False.elim ((mass_le ρ xs s).not_gt hf)
  | succ fuel ih =>
    have h := repair_spec ρ hb
    rw [rebuild]
    cases he : repair ρ xs s with
    | none => exact he
    | some r =>
      rw [he] at h
      have heq := listGroup_cons_eq r s h.1
      have hlt := h.2
      exact ih (s := r :: s) (by rw [heq]; exact hb) (by omega)

theorem repair_done_cons {x : X} (hb : IsBase ρ (x :: xs) (listGroup s))
    (hd : repair ρ (x :: xs) s = none) :
    listGroup (fixing ρ x s) = listGroup s ⊓ ρ.stabilizer x ∧
      repair ρ xs (fixing ρ x s) = none := by
  have h := scan_spec ρ hb.tail (fixing_le ρ x s) (stabilizerList ρ x s)
    (stabilizerList_correct ρ x s).le
  simp only [repair] at hd
  cases he : scan ρ xs (fixing ρ x s) (stabilizerList ρ x s) with
  | none =>
    rw [he] at h hd
    exact ⟨le_antisymm (fixing_le ρ x s) ((stabilizerList_correct ρ x s).symm.le.trans h), hd⟩
  | some =>
    rw [he] at hd
    contradiction

/-- Keep precisely the letters fixing every point of a prefix. -/
def fixMany : List X → List G → List G
  | [], s => s
  | x :: xs, s => fixMany xs (fixing ρ x s)

omit [Fintype X] in
theorem fixMany_length (xs : List X) (s : List G) : (fixMany ρ xs s).length ≤ s.length := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (fixing_length _ _ _)

theorem fixMany_correct (points rest : List X) (hb : IsBase ρ (points ++ rest) (listGroup s))
    (hd : repair ρ (points ++ rest) s = none) (g : G) :
    g ∈ listGroup (fixMany ρ points s) ↔ g ∈ listGroup s ∧ ∀ x ∈ points, ρ.act x g = x := by
  induction points generalizing s with
  | nil => simp [fixMany]
  | cons x points ih =>
    rw [List.cons_append] at hb hd
    obtain ⟨heq, hd'⟩ := repair_done_cons ρ hb hd
    have hb' := hb.tail.mono (fixing_le ρ x s)
    rw [fixMany, ih hb' hd', heq, Subgroup.mem_inf, RightAction.mem_stabilizer,
      List.forall_mem_cons, and_assoc]

/-- Order the requested points first, extending them to a base. -/
def fastPointwise (points rest : List X) (s : List G) : List G :=
  fixMany ρ points (strongList ρ (points ++ rest) s)

theorem fastPointwise_correct (points rest : List X)
    (hb : IsBase ρ (points ++ rest) (listGroup s)) (g : G) :
    g ∈ listGroup (fastPointwise ρ points rest s) ↔
      g ∈ listGroup s ∧ ∀ x ∈ points, ρ.act x g = x := by
  have heq := (strongList_correct ρ hb).1
  have hbase : IsBase ρ (points ++ rest) (listGroup (strongList ρ (points ++ rest) s)) := by
    rwa [heq]
  have hd : repair ρ (points ++ rest) (strongList ρ (points ++ rest) s) = none :=
    rebuild_done ρ _ hb (by omega)
  rw [fastPointwise, fixMany_correct ρ points rest hbase hd, heq]

theorem fastPointwise_length (points rest : List X)
    (hb : IsBase ρ (points ++ rest) (listGroup s)) :
    (fastPointwise ρ points rest s).length ≤
      s.length + (points.length + rest.length) * Fintype.card X := by
  rw [← List.length_append]
  exact (fixMany_length ρ points _).trans (strongList_correct ρ hb).2.1

/-- Count all candidates at each visited tentative chain, even when its
first failure would finish the round early. -/
def rebuildCandidates (xs : List X) : ℕ → List G → ℕ
  | 0, _ => 0
  | fuel+1, s =>
    candidateCount ρ xs s +
      match repair ρ xs s with
      | none => 0
      | some r => rebuildCandidates xs fuel (r :: s)

/-- `fuel` upper bounds the number of rounds. The sum of current list
length and remaining fuel cannot increase. -/
theorem rebuildCandidates_le (xs : List X) (fuel : ℕ) (s : List G) :
    rebuildCandidates ρ xs fuel s ≤
      fuel * (xs.length * (Fintype.card X * (2 * (s.length + fuel)))) := by
  induction fuel generalizing s with
  | zero => simp [rebuildCandidates]
  | succ fuel ih =>
    rw [rebuildCandidates, Nat.succ_mul, Nat.add_comm]
    refine Nat.add_le_add ?_ ((candidateCount_le _ _ _).trans ?_)
    · cases he : repair ρ xs s with
      | none => exact Nat.zero_le _
      | some r =>
        have h := ih (r :: s)
        rw [List.length_cons, Nat.succ_add] at h
        exact h
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

/-- All points of a degree-`v` action can be used once each in the base. -/
theorem rebuildCandidates_full (xs : List X) (s : List G) (hx : xs.length = Fintype.card X) :
    let v := Fintype.card X
    rebuildCandidates ρ xs (v * v + 1) s ≤
      (v * v + 1) * (v * (v * (2 * (s.length + (v * v + 1))))) := by
  simpa only [hx] using rebuildCandidates_le ρ xs (Fintype.card X * Fintype.card X + 1) s

end GI.Sift
