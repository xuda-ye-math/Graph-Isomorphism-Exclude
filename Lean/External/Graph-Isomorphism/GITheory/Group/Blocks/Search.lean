module

public import GITheory.Group.Blocks.Closure

@[expose] public section

/-!
# Searching for a primitive quotient

Test point pairs in the supplied order. A trial succeeds only when it
joins two distinct classes while leaving at least two classes. Each
success strictly increases the set of related pairs. At termination any
proper invariant coarsening would have supplied a successful trial.
-/

namespace GI.Blocks

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
  (ρ : RightAction G X) (points : List X) (s : List G)
  {R : Finset (X × X)} {r : Setoid X}

/-- Search all pairs, including both orders. The current relation is
consulted before running the closure procedure. -/
def pick (R : Finset (X × X)) : Option (X × X) :=
  (points.product points).find? fun p =>
    decide (p ∉ R ∧ close ρ points s (insert p R) ≠ Finset.univ)

def merge (R : Finset (X × X)) : Finset (X × X) :=
  match pick ρ points s R with
  | none => R
  | some p => close ρ points s (insert p R)

theorem pick_some {p : X × X} (h : pick ρ points s R = some p) :
    p ∉ R ∧ close ρ points s (insert p R) ≠ Finset.univ := by
  have he := List.find?_some h
  exact of_decide_eq_true he

theorem merge_grows (R : Finset (X × X)) : R ⊆ merge ρ points s R := by
  rw [merge]
  cases pick ρ points s R with
  | none => exact Finset.Subset.refl _
  | some p => exact (Finset.subset_insert _ _).trans (close_contains _ _ _ _)

theorem merge_closed (hfix : pass ρ points s R = R) (hne : R ≠ Finset.univ) :
    pass ρ points s (merge ρ points s R) = merge ρ points s R ∧
      merge ρ points s R ≠ Finset.univ := by
  rw [merge]
  cases he : pick ρ points s R with
  | none => exact ⟨hfix, hne⟩
  | some p => exact ⟨close_fixed _ _ _ _, (pick_some _ _ _ he).2⟩

theorem pick_none (h : merge ρ points s R = R) : pick ρ points s R = none := by
  rw [merge] at h
  cases he : pick ρ points s R with
  | none => rfl
  | some p =>
    rw [he] at h
    apply False.elim
    apply (pick_some _ _ _ he).1
    exact h ▸ close_contains ρ points s (insert p R) (Finset.mem_insert_self _ _)

omit [DecidableEq X] in
theorem refines_proper (hR : Refines R r) (hne : r ≠ ⊤) : R ≠ Finset.univ := by
  intro he
  apply hne
  exact Setoid.eq_top_iff.mpr fun x y => @hR (x, y) (he.symm ▸ Finset.mem_univ _)

theorem maximal_of_stopped (hpts : ∀ x, x ∈ points) (hstop : merge ρ points s R = R)
    (hr : ρ.Invariant r) (hne : r ≠ ⊤) (hle : Refines R r) {x y : X} (h : r x y) :
    (x, y) ∈ R := by
  by_contra hmiss
  have hseed : Refines (insert (x, y) R) r := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h
    · exact hle hp
  have hproper := refines_proper (close_refines ρ points s hr hseed) hne
  have hfail := List.find?_eq_none.mp (pick_none ρ points s hstop) (x, y)
    (List.mem_product.mpr ⟨hpts x, hpts y⟩)
  exact hfail (decide_eq_true ⟨hmiss, hproper⟩)

/-- Begin with the least invariant equivalence relation. The bounded
outer loop has one position per ordered pair. -/
def search : Finset (X × X) :=
  rounds (merge ρ points s) (close ρ points s ∅) (Fintype.card (X × X))

theorem search_stopped : merge ρ points s (search ρ points s) = search ρ points s :=
  rounds_fixed _ (merge_grows ρ points s) _

theorem search_closed [Nontrivial X] :
    pass ρ points s (search ρ points s) = search ρ points s ∧
      search ρ points s ≠ Finset.univ := by
  let S := close ρ points s ∅
  have hbot : (⊥ : Setoid X) ≠ ⊤ := by
    obtain ⟨a, b, h⟩ := exists_pair_ne X
    exact fun he => h (Setoid.eq_top_iff.mp he a b)
  have hS : Refines S ⊥ := close_refines ρ points s ρ.invariant_bot (by
    intro p hp
    exact False.elim (Finset.notMem_empty p hp))
  suffices ∀ n, pass ρ points s (rounds (merge ρ points s) S n) = rounds (merge ρ points s) S n ∧
      rounds (merge ρ points s) S n ≠ Finset.univ from this _
  intro n
  induction n with
  | zero => exact ⟨close_fixed _ _ _ _, refines_proper hS hbot⟩
  | succ _ ih => exact merge_closed _ _ _ ih.1 ih.2

variable [Nontrivial X] (hpts : ∀ x, x ∈ points)

/-- The computed relation equipped with its proof of equivalence. -/
def partition : Setoid X := asSetoid ρ points s hpts (search_closed ρ points s).1

theorem search_maximal (hgen : listGroup s = ⊤) :
    ρ.MaximalPartition (partition ρ points s hpts) := by
  have hfixed := (search_closed ρ points s).1
  refine ⟨asSetoid_invariant _ _ _ hpts hgen hfixed, ?_, ?_⟩
  · intro htop
    apply (search_closed ρ points s).2
    apply Finset.eq_univ_of_forall
    intro p
    exact Setoid.eq_top_iff.mp htop p.1 p.2
  · intro t ht hne hle x y hxy
    exact maximal_of_stopped _ _ _ hpts (search_stopped ρ points s) ht hne
      (fun _ h => hle h) hxy

/-- The algorithm computes a primitive quotient of the given transitive
action. Its class sizes are equal by `RightAction.Transitive.equal_blocks`. -/
theorem search_primitive (hgen : listGroup s = ⊤) (ht : ρ.Transitive) :
    (ρ.onBlocks (partition ρ points s hpts)
      (search_maximal ρ points s hpts hgen).invariant).Primitive :=
  (search_maximal ρ points s hpts hgen).primitive ht

end GI.Blocks
