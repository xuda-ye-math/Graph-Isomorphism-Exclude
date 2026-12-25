module

public import GITheory.Table.Subset.Grouping

@[expose] public section

/-!
# The empty set and the singleton rows
-/

namespace GI.Tables.Subset

variable {G X : Type*} [Group G] (ρ : RightAction G X)
    (T : Table G (Finset X))

theorem good_all (h : Rectangle T) (m : ℕ) : Good T m :=
  fun _ _ _ _ _ _ _ _ => @h _ _ _ _

def singles : Table G X := fun i j => T {i} {j}

theorem singles_rectangle (h : Good T 1) : Rectangle (singles T) :=
  fun _ _ _ _ => @h {_} {_} {_} {_} (by exact le_of_eq (Finset.card_singleton _))
    (le_of_eq (Finset.card_singleton _)) (le_of_eq (Finset.card_singleton _))
    (le_of_eq (Finset.card_singleton _))

theorem act_univ [Fintype X] (g : G) : (action ρ).act Finset.univ g = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  exact (card_act ρ _ _).ge

theorem match_one [Fintype X] :
    Match ρ T 1 = T ∅ ∅ ∩ Exact ρ (singles T) Finset.univ Finset.univ := by
  ext g
  constructor
  · intro h
    refine ⟨by simpa only [act_empty] using h ∅ (by simp),act_univ ρ g,?_⟩
    intro i _
    simpa only [act_singleton,singles] using h {i} (by simp)
  · intro h i hi
    by_cases he : i.card = 0
    · rw [Finset.card_eq_zero.mp he,act_empty]
      exact h.1
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show i.card = 1 by omega)
    rw [act_singleton]
    exact h.2.2 x (Finset.mem_univ _)

end GI.Tables.Subset
