module

public import GITheory.Table.Label.Padding
public import GITheory.Table.Subset.Domain
public import GITheory.Table.Subset.One

@[expose] public section

/-!
# One row of the target-subset dynamic program

For each fixed source prefix compute answers on every target subset.
To add a new source point try every target in that subset, imposing
the corresponding entry and the preceding answer on its complement.
Only one full list of target subsets is needed at each stage.
-/

namespace GI.Tables.Label.Frontier

variable {H : Type} [Group H] {m : ℕ}

def masks (m : ℕ) := Subset.choices (List.finRange m) m

theorem present (Y : Finset (Fin m)) : Y ∈ masks m :=
  (Subset.mem_choices _ List.mem_finRange).mpr (by simpa using Finset.card_le_univ Y)

theorem count (m : ℕ) : (masks m).length = 2 ^ m := by
  have hn : (masks m).Nodup := Subset.choices_nodup (List.nodup_finRange m) m
  have he : (masks m).toFinset = (Finset.univ : Finset (Fin m)).powerset := by
    ext Y
    exact iff_of_true (List.mem_toFinset.mpr (present Y))
      (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_powerset, Finset.card_univ,
    Fintype.card_fin]

variable (ρ : RightAction H (Fin m)) (T : Table H (Fin m))
    (X Y : Finset (Fin m)) (x : Fin m)

def branch (y : Fin m) : Set H :=
  if y ∈ Y then T x y ∩ Subset.Exact ρ T X (Y \ {y}) else ∅

theorem step (hc : Compatible ρ T) (hx : x ∉ X) :
    (⋃ y, branch ρ T X Y x y) = Subset.Exact ρ T (insert x X) Y := by
  have hp : ({x} : Finset (Fin m)) ⊆ insert x X := Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self _ _)
  have hd : insert x X \ ({x} : Finset (Fin m)) = X := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx]
  ext g
  constructor
  · intro hg
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hg
    unfold branch at hy
    split at hy
    · rename_i h
      apply Subset.exact_join ρ T _ _ hp (Finset.singleton_subset_iff.mpr h)
      · exact (Subset.exact_singleton _ _ _ _ _).mpr ⟨hc.moves hy.1,hy.1⟩
      · rw [hd]
        exact hy.2
    · exact False.elim hy
  intro hg
  obtain ⟨Q,hq,he,ha,hb⟩ := Subset.exact_split ρ T _ _ hp hg
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp (he.trans (Finset.card_singleton x))
  rw [hd] at hb
  apply Set.mem_iUnion.mpr
  refine ⟨y,?_⟩
  rw [branch, ite_eq_left (Finset.singleton_subset_iff.mp hq)]
  exact ⟨((Subset.exact_singleton _ _ _ _ _).mp ha).2,hb⟩

theorem closed (hc : Compatible ρ T) (hx : x ∉ X) :
    TernaryClosed (⋃ y, branch ρ T X Y x y) := by
  rw [step _ _ _ _ _ hc hx]
  exact (Subset.exact_rectangle ρ T hc.ternary).entry _ _

theorem full : Subset.Exact ρ T Finset.univ Finset.univ = Matches ρ T := by
  ext g
  exact ⟨fun h i => h.2 _ (Finset.mem_univ i),
    fun h => ⟨Subset.act_univ ρ g, fun i _ => h i⟩⟩

end GI.Tables.Label.Frontier
