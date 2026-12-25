module

public import GITheory.Group.Sift.Progress

@[expose] public section

/-!
# Building strong generators with bounded intermediate lists

Test the Schreier generators against the tentative lower levels. A missing
image is repaired by adding just one residual at the top and rebuilding.
The group is unchanged, and each rebuild increases the number of stored
orbit representatives. For a base of length at most the action degree this
allows at most the square of the degree many additions.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] (ρ : RightAction G X) [DecidableEq X] [Fintype X]
  {xs : List X} {s : List G} {K : Subgroup G}

/-- Search a candidate list for the first missing residual. -/
def scan (xs : List X) (s candidates : List G) : Option G :=
  candidates.findSome? (missing ρ xs s)

theorem scan_spec (hb : IsBase ρ xs K) (hs : listGroup s ≤ K)
    (candidates : List G) (hc : listGroup candidates ≤ K) :
    match scan ρ xs s candidates with
    | none => listGroup candidates ≤ listGroup s
    | some r => r ∈ K ∧ mass ρ xs s < mass ρ xs (r :: s) := by
  induction candidates with
  | nil =>
    change listGroup [] ≤ listGroup s
    exact (Subgroup.closure_le _).mpr (by simp)
  | cons g rest ih =>
    obtain ⟨hg, ht⟩ := (listGroup_cons_le _ _ _).mp hc
    have h := missing_spec ρ hb hs hg
    rw [scan, List.findSome?_cons]
    cases he : missing ρ xs s g with
    | none =>
      rw [he] at h
      have htail := ih ht
      unfold scan at htail
      cases he' : List.findSome? (missing ρ xs s) rest with
      | none =>
        rw [he'] at htail
        exact (listGroup_cons_le _ _ _).mpr ⟨h, htail⟩
      | some =>
        rw [he'] at htail
        exact htail
    | some =>
      rw [he] at h
      exact h

/-- Each level forms a Schreier list from a filtered sublist of the
current generators. No such list is passed unchanged to a lower level. -/
def repair : List X → List G → Option G
  | [], _ => none
  | x :: xs, s =>
    let lower := fixing ρ x s
    match scan ρ xs lower (stabilizerList ρ x s) with
    | some r => some r
    | none => repair xs lower

theorem repair_spec (hb : IsBase ρ xs (listGroup s)) :
    match repair ρ xs s with
    | none => Certified ρ (listGroup s) (tentative ρ xs s)
    | some r => r ∈ listGroup s ∧ mass ρ xs s < mass ρ xs (r :: s) := by
  induction xs generalizing s with
  | nil =>
    have hbot : listGroup s = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg => hb g hg (by simp)
    rw [repair, tentative, hbot]
    exact .nil
  | cons x xs ih =>
    have hl := fixing_le ρ x s
    have h := scan_spec ρ hb.tail hl (stabilizerList ρ x s)
      (stabilizerList_correct ρ x s).le
    simp only [repair]
    cases he : scan ρ xs (fixing ρ x s) (stabilizerList ρ x s) with
    | some r =>
      rw [he] at h
      exact ⟨h.1.1, mass_grows_below ρ x xs s r h.1.2 h.2⟩
    | none =>
      rw [he] at h
      have heq := le_antisymm hl ((stabilizerList_correct ρ x s).symm.le.trans h)
      have htail := ih (hb.tail.mono hl)
      cases he' : repair ρ xs (fixing ρ x s) with
      | none =>
        rw [he'] at htail
        apply Certified.cons
        rw [← heq]
        exact htail
      | some r =>
        rw [he'] at htail
        have hr := hl htail.1
        exact ⟨hr.1, mass_grows_below ρ x xs s r hr.2 htail.2⟩

/-- The fuel counts tests of tentative chains, including the last
successful test. Failure to complete will be ruled out by the mass bound. -/
def rebuild (xs : List X) : ℕ → List G → List G
  | 0, s => s
  | fuel+1, s =>
    match repair ρ xs s with
    | none => s
    | some r => rebuild xs fuel (r :: s)

theorem rebuild_invariant (fuel : ℕ) (hb : IsBase ρ xs (listGroup s)) :
    listGroup (rebuild ρ xs fuel s) = listGroup s ∧
      (rebuild ρ xs fuel s).length + mass ρ xs s ≤
        s.length + mass ρ xs (rebuild ρ xs fuel s) := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ fuel ih =>
    have h := repair_spec ρ hb
    rw [rebuild]
    cases he : repair ρ xs s with
    | none => exact ⟨rfl, le_rfl⟩
    | some r =>
      rw [he] at h
      have heq := listGroup_cons_eq r s h.1
      obtain ⟨he', hle⟩ := ih (s := r :: s) (by rw [heq]; exact hb)
      refine ⟨he'.trans heq, ?_⟩
      rw [List.length_cons] at hle
      have hlt := h.2
      dsimp only
      omega

/-- The result is certified whenever the remaining fuel exceeds the
number of unfilled orbit positions. -/
theorem rebuild_certified (fuel : ℕ) (hb : IsBase ρ xs (listGroup s))
    (hf : xs.length * Fintype.card X < mass ρ xs s + fuel) :
    Certified ρ (listGroup s) (tentative ρ xs (rebuild ρ xs fuel s)) := by
  induction fuel generalizing s with
  | zero => exact False.elim ((mass_le ρ xs s).not_gt hf)
  | succ fuel ih =>
    have h := repair_spec ρ hb
    rw [rebuild]
    cases he : repair ρ xs s with
    | none =>
      rw [he] at h
      exact h
    | some r =>
      rw [he] at h
      have heq := listGroup_cons_eq r s h.1
      have hlt := h.2
      rw [← heq]
      exact ih (by rw [heq]; exact hb) (by omega)

/-- Total size of the candidate lists checked in a single rebuild,
counting every level even if a failure is found earlier. -/
def candidateCount : List X → List G → ℕ
  | [], _ => 0
  | x :: xs, s => (stabilizerList ρ x s).length + candidateCount xs (fixing ρ x s)

theorem candidateCount_le (xs : List X) (s : List G) :
    candidateCount ρ xs s ≤ xs.length * (Fintype.card X * (2 * s.length)) := by
  induction xs generalizing s with
  | nil => simp [candidateCount]
  | cons x xs ih =>
    rw [candidateCount, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ((ih _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fixing_length ρ x s)))))
      (stabilizerList_length ρ x s)

/-- Fixed fuel for the control loop. -/
def strongList (xs : List X) (s : List G) :=
  rebuild ρ xs (xs.length * Fintype.card X + 1) s

theorem strongList_correct (hb : IsBase ρ xs (listGroup s)) :
    listGroup (strongList ρ xs s) = listGroup s ∧
      (strongList ρ xs s).length ≤ s.length + xs.length * Fintype.card X ∧
      Certified ρ (listGroup s) (tentative ρ xs (strongList ρ xs s)) := by
  obtain ⟨h, hle⟩ := rebuild_invariant ρ (xs.length * Fintype.card X + 1) hb
  refine ⟨h, ?_, rebuild_certified ρ _ hb (by omega)⟩
  exact le_trans (Nat.le_add_right _ _) (hle.trans (Nat.add_le_add_left (mass_le _ _ _) _))

/-- Bounded-list implementation of membership. -/
def fastMember [DecidableEq G] (xs : List X) (s : List G) (g : G) : Bool :=
  decide (sift ρ (tentative ρ xs (strongList ρ xs s)) g = 1)

theorem fastMember_correct [DecidableEq G] (hρ : Function.Injective ρ.toPerm)
    (xs : List X) (hx : ∀ x, x ∈ xs) : MembershipSpec (fastMember ρ xs) := by
  intro s g
  have h := strongList_correct ρ (isBase_of_faithful ρ hρ xs hx (listGroup s))
  exact decide_eq_true_iff.trans (h.2.2.sift_iff g)

theorem fastCompress_correct [DecidableEq G] (hρ : Function.Injective ρ.toPerm)
    (xs : List X) (hx : ∀ x, x ∈ xs) (s : List G) :
    listGroup (compressWith (fastMember ρ xs) s) = listGroup s ∧
      (compressWith (fastMember ρ xs) s).length ≤ Nat.card X * Nat.card X := by
  have : Finite G := Finite.of_injective ρ.toPerm hρ
  have hm := fastMember_correct ρ hρ xs hx
  exact ⟨listGroup_compressWith hm s, compressWith_length ρ.toPerm hρ hm s⟩

end GI.Sift
