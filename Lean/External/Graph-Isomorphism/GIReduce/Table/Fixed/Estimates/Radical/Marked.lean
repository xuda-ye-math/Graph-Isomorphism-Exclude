module

public import GITheory.Table.Label.Fiber
public import GIReduce.Table.Label.ActiveOrbit

@[expose] public section

/-!
# Independent local tests on disjoint marked layers

The empty family uses one fixed mark. This keeps the restriction
nonempty even when the entire ambient group is solvable. Each further
column may be numbered or use sparse active letters independently.
-/

namespace GI.Tables.Label.Marking

variable {H : Type} [Group H] {d u : ℕ}

abbrev Admissible (A : Marking H) (d u : ℕ) := Mixed A.layer A.active d u

theorem Part.admissible {A B : Marking H} (f : Part A B) (h : A.Admissible d u) (i : Fin A.m) :
    Nat.card (B.layer.children (f.cluster i)).action.toPerm.range ≤ 2 ^ u ∨
      ((B.layer.children (f.cluster i)).points.length ≤ d ∧
      (B.active.filter fun y => B.layer.parent y = f.cluster i).card ≤ u) := by
  rcases h i with ha|⟨hb,hc⟩
  · exact Or.inl ((f.order i).trans ha)
  exact Or.inr ⟨(f.size i).trans hb,(f.active i).trans hc⟩

theorem admissible {A B : Marking H} (ha : A.Admissible d u) (hb : B.Admissible d u) :
    (A.join B).Admissible d u := by
  intro i
  rcases Join.cases i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (A.first B).admissible ha j
  exact (A.second B).admissible hb j

def singleton (H : Type) [Group H] : Marking H where
  n := 1
  m := 1
  points := RightAction.ofPerm 1
  parents := RightAction.ofPerm 1
  layer := ⟨id,fun i => ⟨i,rfl⟩,fun _ _ => rfl⟩
  active := Finset.univ

theorem one_positive : 1 ≤ (singleton H).active.card := by
  rw [singleton,Finset.card_univ,Fintype.card_fin]

theorem one_stable (S : Subgroup H) :
    Preserves (singleton H).points S (singleton H).active :=
  preserves_of_act fun _ _ _ _ => Finset.mem_univ _

theorem one_admissible (hd : 1 ≤ d) (hu : 1 ≤ u) : (singleton H).Admissible d u := by
  intro i
  right
  rw [Layer.fiber_length]
  have he : (Finset.univ.filter fun x => (singleton H).layer.parent x = i).card ≤ 1 :=
    (Finset.card_le_univ _).trans (Fintype.card_fin 1).le
  exact ⟨he.trans hd,he.trans hu⟩

end GI.Tables.Label.Marking
