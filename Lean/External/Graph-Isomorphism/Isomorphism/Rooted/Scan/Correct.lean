module

public import Isomorphism.Controller.Rooted
public import GIMachine.Graph.Rooted.Round
public import GIMachine.Graph.Rooted.Scan.Word
public import GIReduce.Graph.Rooted.Scan.Exchange

@[expose] public section

/-!
# Exact rooted comparison output

The actual first column of a valid final reply is sufficient. A successful
scan writes all original source positions, with zero at every position
outside the source component. Failure excludes every rooted isomorphism.
-/

namespace GI.Graph.Rooted.Pair

variable {n k w x : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}
    {p : Picture} {data : Bits}
    {h : p.Represents (U G H a b) (R G H a b) k (label G H a b)}

private theorem value_sparse (full : explored (U G H a b) (R G H a b) k = Set.univ)
    (h : p.Represents (U G H a b) (R G H a b) k (label G H a b))
    (f : Map G H a b) {t : Table} {r : ℕ}
    (images : ∀ y : At G a, imageLabel p t r y.val.val = n + (f.val y).val.val) :
    (fun i : Fin n => value n p t r i.val) = sparse f := by
  funext i
  rw [value, sparse]
  by_cases hi : G.connectedComponentMk i = At G a
  · rw [ite_eq_left ((old_left h full i).mpr hi), dite_eq_left hi, images ⟨i, hi⟩, Nat.add_sub_cancel_left]
  · rw [ite_eq_right ((old_left h full i).not.mpr hi), dite_eq_right hi]

theorem finish_correct (valid : h.Valid w x data)
    (full : explored (U G H a b) (R G H a b) k = Set.univ) :
    ∃ result : Option (Map G H a b),
      (result = none ↔ ¬ Nonempty (Map G H a b)) ∧
      finish n a.val p (firstTable p.oldDomain.size x data) = wire result := by
  obtain ⟨s, _, ht⟩ := valid
  let t := firstTable p.oldDomain.size x data
  let d := movers t (p.oldDomain.rank a.val)
  by_cases hz : d.size = 0
  · refine ⟨none, ⟨fun _ => ?_, fun _ => rfl⟩, ?_⟩
    · rintro ⟨f⟩
      exact no_exchange (h := h) ht full hz f.val (Subtype.ext f.property)
    · exact ite_eq_left hz
  · obtain ⟨f, he, images⟩ := exchange_row (h := h) ht full hz
    let result : Map G H a b := ⟨f, congrArg Subtype.val he⟩
    refine ⟨some result, ⟨by intro e; contradiction, fun ne => (ne ⟨result⟩).elim⟩, ?_⟩
    have rows := value_sparse full h result images
    change (if d.size = 0 then [false] else
      true :: (Codec.nat.vector n).put (fun i => value n p t (d.select 0) i.val)) = _
    rw [ite_eq_right hz, rows]
    rfl

end GI.Graph.Rooted.Pair
