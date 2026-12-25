module

public import GIReduce.Vector.Selection.Search
public import GITheory.Vector.Selection.Map

@[expose] public section

/-!
# Select a seed on the current positions

A class shorter than the target is taken in full. Otherwise the search
works in the original hierarchy with the retained positions marked.
Only the embedding is needed by the computation.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X L Y : Type} [Group G] [Group L] {ρ : RightAction G X}
    {σ : RightAction L Y} {d D : ℕ}

namespace Track

variable [DecidableEq X] (T : Track ρ σ) (A : Family ρ d D) (E : Finset Y) (b : ℕ)

def seed : Finset Y :=
  if b ≤ E.card then E.filter fun y => T.keep y ∈ A.choose (E.map T.keep) b else E

theorem seed_subset : T.seed A E b ⊆ E := by
  unfold seed
  split
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.refl _

theorem seed_map (hb : 0 < b) (he : b ≤ E.card) :
    (T.seed A E b).map T.keep = A.choose (E.map T.keep) b := by
  have h := (A.choose_spec (E.map T.keep) b hb (by rwa [Finset.card_map])).2.1
  rw [seed,ite_eq_left he]
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp (h hx)
    exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hx⟩,rfl⟩

theorem seed_small (he : E.card < b) : T.seed A E b = E :=
  ite_eq_right (not_le.mpr he)

theorem seed_card (hb : 0 < b) :
    min b E.card ≤ (T.seed A E b).card ∧ (T.seed A E b).card ≤ 2*b := by
  rcases le_or_gt b E.card with he|he
  · rw [min_eq_left he,← Finset.card_map T.keep,T.seed_map A E b hb he]
    exact (A.choose_spec (E.map T.keep) b hb (by rwa [Finset.card_map])).2.2
  · rw [T.seed_small A E b he]
    omega

theorem seed_realizes (hb : 0 < b) (he : b ≤ E.card) :
    ∃ v ∈ A.sites, v.Realizes (E.map T.keep) ((T.seed A E b).map T.keep) b := by
  rw [T.seed_map A E b hb he]
  exact (A.choose_spec (E.map T.keep) b hb (by rwa [Finset.card_map])).1

end Track
end GI.Selection
