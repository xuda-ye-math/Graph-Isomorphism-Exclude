module

public import GIReduce.Bound.Quartic.Inflation.Transport.Traversal

@[expose] public section

/-!
# Positions in their supplied order

A position receives its rank in the actual input list. Filtering
this order and taking an initial segment commute with the embedding
of the numbered positions, including the empty domain.
-/

noncomputable section

namespace GI.Position.Equalizer.Ordered

open GI.Position.Batches GI.Faithful GI.FiniteAlgebra.Transport

variable {X : Type} [DecidableEq X] (d : Tables.Subset.Domain X)

def index : X ≃ Fin d.points.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (d.full x)⟩
  invFun i := d.points.get i
  left_inv x := List.idxOf_get (List.idxOf_lt_length_of_mem (d.full x))
  right_inv i := Fin.ext (List.get_idxOf d.distinct i)

variable [Fintype X]

theorem length : d.points.length = Fintype.card X := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (index d)).symm

def number : X ≃ Fin (Fintype.card X) :=
  (index d).trans (finCongr (length d))

abbrev slot := (number d).symm.toEmbedding

theorem rank (x : X) : (number d x).val = d.points.idxOf x := rfl

theorem listing : (List.finRange (Fintype.card X)).map (slot d) = d.points := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,length]
  intro j hj _
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem whole : Finset.univ.map (slot d) = Finset.univ := by
  ext x
  exact iff_of_true (Finset.mem_map.mpr ⟨number d x,Finset.mem_univ _,
    (number d).symm_apply_apply x⟩) (Finset.mem_univ _)

theorem inside (I : Finset (Fin (Fintype.card X))) :
    d.inside (I.map (slot d)) =
      ((Positions.numbers (Fintype.card X)).inside I).map (slot d) := by
  unfold Tables.Subset.Domain.inside
  rw [← listing d,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp

theorem first (I : Finset (Fin (Fintype.card X))) (n : ℕ) :
    d.first (I.map (slot d)) n =
      ((Positions.numbers (Fintype.card X)).first I n).map (slot d) := by
  rw [Tables.Subset.Domain.first,inside,← List.map_take,Tables.Subset.Domain.first]
  ext x
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_map]

end GI.Position.Equalizer.Ordered

