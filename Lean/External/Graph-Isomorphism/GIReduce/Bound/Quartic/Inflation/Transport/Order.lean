module

public import GIReduce.Bound.Quartic.Inflation.Transport.Action
public import GIReduce.Bound.Quartic.Inflation.Transport.Traversal

@[expose] public section

/-!
# The order of marks in the product listing

Each block contributes one identity mark, independently of the place
of the identity in the kernel list. Filtering the product listing
therefore preserves every prefix of the active positions.
-/

namespace GI.Faithful.Layer.Marked

open GI.Position.Equalizer

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (D : Tables.Subset.Domain f.ker) [DecidableEq f.ker]

omit [DecidableEq f.ker] in
theorem mem_embed (I : Finset (Fin q)) (i : Fin q) (y : f.ker) :
    (i,y) ∈ I.map (embed f) ↔ i ∈ I ∧ y = 1 := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp h
    change (j, (1 : f.ker)) = (i,y) at e
    cases e
    exact ⟨hj,rfl⟩
  rintro ⟨hi,rfl⟩
  exact Finset.mem_map.mpr ⟨i,hi,rfl⟩

theorem identity_row : D.inside {1} = [1] := by
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp
    ((D.inside_length {1}).trans (Finset.card_singleton _))
  have h := (D.mem_inside {1} 1).mpr (Finset.mem_singleton_self _)
  rw [hy, List.mem_singleton] at h
  exact hy.trans (congrArg (fun z => [z]) h.symm)

theorem row (I : Finset (Fin q)) (i : Fin q) :
    (D.points.map (fun y => (i,y))).filter (fun x => decide (x ∈ I.map (embed f))) =
      if i ∈ I then [(i,1)] else [] := by
  rw [List.filter_map]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    have he : D.points.filter
        ((fun x => decide (x ∈ I.map (embed f))) ∘ fun y => (i,y)) = D.inside {1} := by
      apply List.filter_congr
      intro y _
      simp only [Function.comp_apply, mem_embed, hi, true_and, Finset.mem_singleton]
    rw [he, identity_row]
    rfl
  rw [ite_eq_right hi]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun y _ h => hi ((mem_embed f I i y).mp (of_decide_eq_true h)).1

theorem inside (I : Finset (Fin q)) :
    (Layer.positions f D q).inside (I.map (embed f)) =
      ((Positions.numbers q).inside I).map (embed f) := by
  change (List.finRange q ×ˢ D.points).filter (fun x => decide (x ∈ I.map (embed f))) =
    ((List.finRange q).filter (fun x => decide (x ∈ I))).map (embed f)
  generalize List.finRange q = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.product_cons, List.filter_append, row, ih, List.filter_cons]
    by_cases hi : i ∈ I <;> simp [hi]
    rfl

theorem first (I : Finset (Fin q)) (m : ℕ) :
    (Layer.positions f D q).first (I.map (embed f)) m =
      ((Positions.numbers q).first I m).map (embed f) := by
  rw [Tables.Subset.Domain.first, inside, ← List.map_take, Tables.Subset.Domain.first]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]

theorem restriction :
    MarkedRestriction (target p f) (Layer.positions f D q) (outerAction p f) (embed f)
      (MarkedGraph.graph (diagonal p f)).range :=
  ⟨first f D, act p f⟩

end GI.Faithful.Layer.Marked
