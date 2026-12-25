module

public import GITheory.Table.Subset.Basic

@[expose] public section

/-!
# Splitting a point table by its source

One arbitrary subset of the source is fixed. Its target ranges over
subsets of the same size. Solutions on the two pieces must use the
same element of the group.
-/

namespace GI.Tables.Subset

variable {G X : Type*} [Group G] [DecidableEq X] (ρ : RightAction G X)
    (T : Table G X) (I J : Finset X) {P Q : Finset X}

theorem act_sdiff (g : G) : (action ρ).act (I \ J) g = (action ρ).act I g \ (action ρ).act J g :=
  Finset.map_sdiff _ _

omit [DecidableEq X] in
theorem exact_card {g : G} (h : g ∈ Exact ρ T I J) : I.card = J.card :=
  (card_act ρ I g).symm.trans (congrArg Finset.card h.1)

theorem exact_join (hp : P ⊆ I) (hq : Q ⊆ J) {g : G}
    (h : g ∈ Exact ρ T P Q) (e : g ∈ Exact ρ T (I \ P) (J \ Q)) :
    g ∈ Exact ρ T I J := by
  constructor
  · calc
      _ = (action ρ).act (P ∪ I \ P) g := by rw [Finset.union_sdiff_of_subset hp]
      _ = _ := by rw [act_union,h.1,e.1,Finset.union_sdiff_of_subset hq]
  · intro i hi
    by_cases he : i ∈ P
    · exact h.2 _ he
    · exact e.2 _ (Finset.mem_sdiff.mpr ⟨hi,he⟩)

theorem exact_split (hp : P ⊆ I) {g : G} (hg : g ∈ Exact ρ T I J) :
    ∃ Q ⊆ J, Q.card = P.card ∧ g ∈ Exact ρ T P Q ∧
      g ∈ Exact ρ T (I \ P) (J \ Q) := by
  refine ⟨(action ρ).act P g,?_,card_act ρ _ _,⟨rfl,fun i hi => hg.2 _ (hp hi)⟩,
    ⟨by rw [act_sdiff,hg.1],fun i hi => hg.2 _ (Finset.mem_sdiff.mp hi).1⟩⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (mem_act _).mp hx
  rw [← hg.1]
  exact act_mem ρ (hp hi) _

end GI.Tables.Subset
