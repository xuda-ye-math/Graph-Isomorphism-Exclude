module

public import GITheory.Table.Closure
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Matches between subsets and blocks

A block entry requires one element that bijects the two blocks and meets
all member constraints. Its rectangle law follows by tracking an individual
point through the three bijections. The subset recurrence gives exact
entries by intersections and unions, including on the empty subset.
-/

namespace GI

variable {G X Y : Type*} [Group G] {ρ : RightAction G X} {T : Table G X}

namespace RightAction

/-- Act on arbitrary subsets by direct image. -/
def onSets (ρ : RightAction G X) : RightAction G (Set X) where
  act A g := (ρ.actEquiv g) '' A
  act_one A := by
    have he : ⇑(ρ.actEquiv 1) = id := funext ρ.act_one
    rw [he, Set.image_id]
  act_mul A g h := by
    rw [Set.image_image, ρ.actEquiv_mul]
    rfl

theorem onSets_act (ρ : RightAction G X) (A : Set X) (g : G) :
    ρ.onSets.act A g = (ρ.actEquiv g) '' A := rfl

@[simp] theorem mem_act_set (ρ : RightAction G X) (x : X) (g : G) (A : Set X) :
    ρ.act x g ∈ ρ.onSets.act A g ↔ x ∈ A :=
  (ρ.actEquiv g).injective.mem_set_image

theorem mem_act_set_iff (ρ : RightAction G X) (x : X) (g : G) (A : Set X) :
    x ∈ ρ.onSets.act A g ↔ ρ.act x g⁻¹ ∈ A := by
  rw [← ρ.mem_act_set (ρ.act x g⁻¹) g A, ρ.inv_act]

@[simp] theorem onSets_univ (ρ : RightAction G X) (g : G) :
    ρ.onSets.act Set.univ g = Set.univ :=
  Set.image_univ_of_surjective (ρ.actEquiv g).surjective

end RightAction

/-- Complete matches from one subset onto another. -/
def subsetTable (ρ : RightAction G X) (T : Table G X) : Table G (Set X) :=
  fun A B => {g | ρ.onSets.act A g = B ∧ ∀ i ∈ A, g ∈ T i (ρ.act i g)}

theorem Compatible.subsets (ht : Compatible ρ T) : Compatible ρ.onSets (subsetTable ρ T) where
  moves _ _ _ hg := hg.1
  ternary := by
    intro A A' B B' g h k hg hh hk
    refine ⟨ρ.onSets.act_ternary hg.1 hh.1 hk.1, ?_⟩
    intro i hi
    have hj : ρ.act i g ∈ B := hg.1 ▸ (ρ.mem_act_set _ _ _).mpr hi
    have hi' : ρ.act (ρ.act i g) h⁻¹ ∈ A' := by
      rw [← ρ.mem_act_set_iff, hh.1]
      exact hj
    have hm := hh.2 _ hi'
    rw [ρ.inv_act] at hm
    rw [ρ.act_mul, ρ.act_mul]
    exact ht.ternary (hg.2 _ hi) hm (hk.2 _ hi')

theorem subsetTable_univ (ρ : RightAction G X) (T : Table G X) :
    subsetTable ρ T Set.univ Set.univ = Matches ρ T := by
  ext g
  exact ⟨fun h i => h.2 i (Set.mem_univ i), fun h => ⟨ρ.onSets_univ g, fun i _ => h i⟩⟩

theorem subsetTable_empty (ρ : RightAction G X) (T : Table G X) :
    subsetTable ρ T ∅ ∅ = Set.univ := by
  ext g
  simp [subsetTable, RightAction.onSets_act]

theorem subsetTable_card_ne {A B : Set X} (hne : A.ncard ≠ B.ncard) :
    subsetTable ρ T A B = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  apply hne
  rw [← hg.1, ρ.onSets_act, Set.ncard_image_of_injective _ (ρ.actEquiv g).injective]

theorem subsetTable_singleton (ht : Compatible ρ T) (i j : X) :
    subsetTable ρ T {i} {j} = T i j := by
  ext g
  constructor
  · intro h
    have he : ρ.act i g = j := Set.mem_singleton_iff.mp
      (h.1 ▸ (ρ.mem_act_set i g {i}).mpr (Set.mem_singleton i))
    rw [← he]
    exact h.2 _ (Set.mem_singleton i)
  · intro h
    have he := ht.moves h
    refine ⟨?_, ?_⟩
    · rw [ρ.onSets_act, Set.image_singleton, ρ.actEquiv_apply, he]
    · rintro _ rfl
      rwa [he]

/-- Delete the matched row and column. The union is over candidate targets,
and within each branch the two conditions must hold for the same element. -/
theorem subsetTable_step (ht : Compatible ρ T) {A B : Set X} {i : X} (hi : i ∈ A) :
    subsetTable ρ T A B =
      ⋃ j ∈ B, T i j ∩ subsetTable ρ T (A \ {i}) (B \ {j}) := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · intro h
    have hj : ρ.act i g ∈ B := h.1 ▸ (ρ.mem_act_set i g A).mpr hi
    refine ⟨ρ.act i g, hj, h.2 _ hi, ?_, fun x hx => h.2 x hx.1⟩
    rw [ρ.onSets_act, Set.image_sdiff (ρ.actEquiv g).injective, Set.image_singleton,
      ← ρ.onSets_act, h.1, ρ.actEquiv_apply]
  · rintro ⟨j, hj, hg, he, hall⟩
    have hmove := ht.moves hg
    refine ⟨?_, ?_⟩
    · have hA : insert i (A \ {i}) = A := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hi]
      rw [← hA, ρ.onSets_act, Set.image_insert_eq, ← ρ.onSets_act, he,
        ρ.actEquiv_apply, hmove, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hj]
    · intro x hx
      by_cases hxi : x = i
      · rwa [hxi, hmove]
      · exact hall x (Set.mem_sdiff_singleton.mpr ⟨hx, hxi⟩)

/-- The branch merger can rely on closure of the union, even though
arbitrary unions of cosets need not be cosets. -/
theorem subsetTable_branches (ht : Compatible ρ T) {A B : Set X} {i : X} (hi : i ∈ A) :
    TernaryClosed (⋃ j ∈ B, T i j ∩ subsetTable ρ T (A \ {i}) (B \ {j})) := by
  rw [← subsetTable_step ht hi]
  exact ht.subsets.ternary.entry A B

/-- Block labels may be any injective indexing of an invariant cover. -/
def blockTable (ρ : RightAction G X) (T : Table G X) (blocks : Y → Set X) : Table G Y :=
  fun a b => subsetTable ρ T (blocks a) (blocks b)

theorem Compatible.blocks (ht : Compatible ρ T) (σ : RightAction G Y)
    (blocks : Y → Set X) (hinj : Function.Injective blocks)
    (hact : ∀ a g, blocks (σ.act a g) = ρ.onSets.act (blocks a) g) :
    Compatible σ (blockTable ρ T blocks) where
  moves a _ g h := hinj ((hact a g).trans h.1)
  ternary _ _ _ _ _ _ _ hg hh hk := ht.subsets.ternary hg hh hk

/-- If the blocks cover the points, matching the table of blocks is
equivalent to matching the original table. Overlaps are allowed. -/
theorem matches_blocks (σ : RightAction G Y) (blocks : Y → Set X)
    (hact : ∀ a g, blocks (σ.act a g) = ρ.onSets.act (blocks a) g)
    (hcover : ∀ x, ∃ a, x ∈ blocks a) :
    Matches σ (blockTable ρ T blocks) = Matches ρ T := by
  ext g
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := hcover i
    exact (h a).2 i ha
  · intro h a
    exact ⟨(hact a g).symm, fun i _ => h i⟩

end GI
