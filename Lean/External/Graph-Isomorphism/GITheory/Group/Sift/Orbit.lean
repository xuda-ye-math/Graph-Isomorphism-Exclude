module

public import GITheory.Group.Sift
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# Explicit orbit representatives

Starting at the identity, each round appends all products with one
generator or inverse and keeps the first representative of each image.
If any orbit point is missing, the next round strictly increases the
number of images. Thus a fixed number of rounds suffices.
-/

namespace GI.Sift

variable {G X : Type*} [Group G]

/-- Letters available in a single step of the orbit search. -/
def letters (s : List G) : List G := s ++ s.map (·⁻¹)

@[simp] theorem letters_length (s : List G) : (letters s).length = 2 * s.length := by
  simp [letters, two_mul]

theorem letters_mem {s : List G} {a : G} (ha : a ∈ letters s) : a ∈ listGroup s := by
  rcases List.mem_append.mp ha with h | h
  · exact Subgroup.subset_closure h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact (listGroup s).inv_mem (Subgroup.subset_closure hb)

/-- Right-word induction with generators and inverses treated alike. -/
theorem word_induction {s : List G} {g : G} (hg : g ∈ listGroup s) {P : G → Prop}
    (base : P 1) (step : ∀ x ∈ listGroup s, ∀ a ∈ letters s, P x → P (x * a)) : P g :=
  Subgroup.closure_induction_right (p := fun y _ => P y) base
    (fun x hx a ha => step x hx a (List.mem_append_left _ ha))
    (fun x hx _ ha => step x hx _ (List.mem_append_right _ (List.mem_map_of_mem ha))) hg

variable (ρ : RightAction G X) (x : X) [DecidableEq X]

/-- Keep the earliest representative of each image. -/
def prune : List G → List G
  | [] => []
  | r :: l => r :: (prune l).filter fun t => decide (ρ.act x t ≠ ρ.act x r)

theorem prune_sublist (l : List G) : (prune ρ x l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih => exact .cons_cons _ (List.filter_sublist.trans ih)

theorem prune_nodup (l : List G) : ((prune ρ x l).map (ρ.act x)).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [prune, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih.sublist (List.filter_sublist.map _)⟩
    intro h
    obtain ⟨r, hr, he⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hr).2 he

theorem prune_images (l : List G) (y : X) :
    y ∈ (prune ρ x l).map (ρ.act x) ↔ y ∈ l.map (ρ.act x) := by
  constructor
  · exact fun h => ((prune_sublist ρ x l).map (ρ.act x)).subset h
  · induction l with
    | nil => simp
    | cons a l ih =>
      rw [prune, List.map_cons, List.mem_cons, List.map_cons, List.mem_cons]
      rintro (rfl | h)
      · exact Or.inl rfl
      by_cases he : y = ρ.act x a
      · exact Or.inl he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (ih h)
      exact Or.inr (List.mem_map.mpr ⟨b, List.mem_filter.mpr
        ⟨hb, decide_eq_true he⟩, rfl⟩)

/-- A complete breadth-first round before removing repeated images. -/
def expand (s l : List G) : List G :=
  l ++ l.flatMap fun r => (letters s).map (r * ·)

omit [DecidableEq X] in
theorem expand_length (s l : List G) :
    (expand s l).length = l.length * (1 + 2 * s.length) := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    simp only [expand, List.length_append, List.flatMap_cons, List.length_cons, List.length_map,
      letters_length, Nat.succ_mul] at ih ⊢
    omega

/-- Partial transversal after a specified number of rounds. -/
def stages (s : List G) : ℕ → List G
  | 0 => [1]
  | n + 1 => prune ρ x (expand s (stages s n))

variable (s : List G)

theorem stages_head (n : ℕ) : ∃ l, stages ρ x s n = 1 :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    rw [stages, expand, hl, List.cons_append, prune]
    exact ⟨_, rfl⟩

theorem stages_one (n : ℕ) : (1 : G) ∈ stages ρ x s n := by
  obtain ⟨l, hl⟩ := stages_head ρ x s n
  rw [hl]
  exact List.mem_cons_self

theorem stages_inside (n : ℕ) : ∀ r ∈ stages ρ x s n, r ∈ listGroup s := by
  induction n with
  | zero =>
    intro r hr
    have : r = 1 := List.mem_singleton.mp hr
    exact this.symm ▸ (listGroup s).one_mem
  | succ n ih =>
    intro r hr
    have h := (prune_sublist ρ x _).subset (show r ∈ prune ρ x (expand s (stages ρ x s n)) from hr)
    rcases List.mem_append.mp h with h | h
    · exact ih _ h
    · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (listGroup s).mul_mem (ih _ ht) (letters_mem ha)

theorem stages_nodup (n : ℕ) : ((stages ρ x s n).map (ρ.act x)).Nodup := by
  cases n with
  | zero => simp [stages]
  | succ => exact prune_nodup ρ x _

/-- Images reached by the given stage. -/
def reached (n : ℕ) : Finset X := ((stages ρ x s n).map (ρ.act x)).toFinset

theorem mem_reached {y : X} {n : ℕ} :
    y ∈ reached ρ x s n ↔ ∃ r ∈ stages ρ x s n, ρ.act x r = y := by
  rw [reached, List.mem_toFinset, List.mem_map]

theorem reached_card (n : ℕ) : (reached ρ x s n).card = (stages ρ x s n).length := by
  rw [reached, List.toFinset_card_of_nodup (stages_nodup ρ x s n), List.length_map]

theorem reached_mono (n : ℕ) : reached ρ x s n ⊆ reached ρ x s (n+1) := by
  intro y hy
  simp only [reached, List.mem_toFinset] at hy ⊢
  rw [stages, prune_images, expand, List.map_append]
  exact List.mem_append_left _ hy

theorem reached_step {y : X} {n : ℕ} (hy : y ∈ reached ρ x s n) {a : G}
    (ha : a ∈ letters s) : ρ.act y a ∈ reached ρ x s (n+1) := by
  obtain ⟨r, hr, rfl⟩ := (mem_reached _ _ _).mp hy
  rw [reached, List.mem_toFinset, stages, prune_images, List.mem_map]
  exact ⟨r * a, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨r, hr, List.mem_map_of_mem ha⟩), ρ.act_mul _ _ _⟩

theorem reached_saturated {n : ℕ} (h : reached ρ x s (n+1) ⊆ reached ρ x s n)
    {g : G} (hg : g ∈ listGroup s) : ρ.act x g ∈ reached ρ x s n := by
  apply word_induction hg
  · exact (mem_reached _ _ _).mpr ⟨1, stages_one _ _ _ _, rfl⟩
  · intro t _ a ha ht
    rw [ρ.act_mul]
    exact h (reached_step ρ x s ht ha)

/-- If the current orbit is still incomplete, every previous round must
have increased its size by at least one. -/
theorem strict_growth {g : G} (hg : g ∈ listGroup s) (n : ℕ)
    (hmiss : ρ.act x g ∉ reached ρ x s n) : n < (reached ρ x s n).card := by
  induction n with
  | zero => simp [reached, stages]
  | succ n ih =>
    have hsub := reached_mono ρ x s n
    have hmiss' : ρ.act x g ∉ reached ρ x s n := fun h => hmiss (hsub h)
    have hlt := Finset.card_lt_card (show reached ρ x s n ⊂ reached ρ x s (n+1) from
      ⟨hsub, fun h => hmiss (hsub (reached_saturated ρ x s h hg))⟩)
    exact Nat.lt_of_le_of_lt (ih hmiss') hlt

variable [Fintype X]

/-- Explicit transversal. Its length is at most the size of the domain. -/
def orbitReps : List G := stages ρ x s (Fintype.card X)

theorem orbitReps_length : (orbitReps ρ x s).length ≤ Fintype.card X := by
  rw [orbitReps, ← reached_card]
  exact Finset.card_le_univ _

theorem orbitReps_complete {g : G} (hg : g ∈ listGroup s) :
    ∃ r ∈ orbitReps ρ x s, ρ.act x r = ρ.act x g := by
  apply (mem_reached _ _ _).mp
  by_contra hmiss
  exact (Finset.card_le_univ _).not_gt (strict_growth ρ x s hg _ hmiss)

theorem orbitReps_inside : ∀ r ∈ orbitReps ρ x s, r ∈ listGroup s :=
  stages_inside ρ x s _

theorem orbitReps_one : (1 : G) ∈ orbitReps ρ x s := stages_one ρ x s _

end GI.Sift
