module

public import GIReduce.Graph.Rooted.Scan.Select

@[expose] public section

/-!
# A moving row supplies the component isomorphism

Once exploration is complete, a moving generator exchanges the roots.
Connectivity then identifies the images of all vertices in the left
component with vertices in the right component. The resulting labels
are the original right labels offset by the common graph order.
-/

namespace GI.Graph.Rooted.Pair

open SimpleGraph

variable {n k : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n} {p : Picture}
    {h : p.Represents (U G H a b) (R G H a b) k (label G H a b)}
    {t : Table} {s : Generators (stageGroup (U G H a b) (R G H a b) k)}

theorem old_left (h : p.Represents (U G H a b) (R G H a b) k (label G H a b))
    (full : explored (U G H a b) (R G H a b) k = Set.univ) (i : Fin n) :
    p.old i.val = 1 ↔ G.connectedComponentMk i = At G a := by
  have right := h.lt (.inr ⟨b, rfl⟩)
  rw [label_right] at right
  rw [h.seen i.val (by omega), full]
  constructor
  · rintro ⟨v, _, eq⟩
    cases v with
    | inl x =>
      rw [label_left] at eq
      rw [← Fin.ext eq]
      exact x.property
    | inr y =>
      rw [label_right] at eq
      omega
  · exact fun hi => ⟨.inl ⟨i, hi⟩, Set.mem_univ _, rfl⟩

variable (ht : t.Tracks s.elems h.old.index
    (stageGroup (U G H a b) (R G H a b) k).subtype)
    (full : explored (U G H a b) (R G H a b) k = Set.univ)

include ht full

theorem no_exchange (hz : (movers t (p.oldDomain.rank a.val)).size = 0)
    (f : (At G a).toSimpleGraph ≃g (At H b).toSimpleGraph) :
    f ⟨a, rfl⟩ ≠ ⟨b, rfl⟩ := by
  intro he
  let g := fullStage full (exchange f) (exchange_preserves_roots f he)
  have fixed := movers_empty ht (atStage full (.inl ⟨a, rfl⟩)) hz g
  have eq : exchange f (.inl ⟨a, rfl⟩) = .inl ⟨a, rfl⟩ := congrArg Subtype.val fixed
  simp only [exchange_inl, reduceCtorEq] at eq

theorem exchange_row (hz : (movers t (p.oldDomain.rank a.val)).size ≠ 0) :
    ∃ f : (At G a).toSimpleGraph ≃g (At H b).toSimpleGraph,
      f ⟨a, rfl⟩ = ⟨b, rfl⟩ ∧ ∀ x : At G a,
      imageLabel p t ((movers t (p.oldDomain.rank a.val)).select 0) x.val.val =
        n + (f x).val.val := by
  obtain ⟨g, moves, images⟩ := movers_select ht (atStage full (.inl ⟨a, rfl⟩)) hz
  have he := moving_exchanges full g moves
  have left := (At G a).connected_toSimpleGraph.preconnected
  have right := (At H b).connected_toSimpleGraph.preconnected
  refine ⟨restrictExchange (fullIso full g) he left right,
    restrictExchange_root _ he left right, fun x => ?_⟩
  have word := congrArg p.oldDomain.select (images (atStage full (.inl x)))
  have result := word.trans (h.old.select_index _)
  change imageLabel p t ((movers t (p.oldDomain.rank a.val)).select 0) x.val.val =
    label G H a b (fullIso full g (.inl x)) at result
  rw [map_left (fullIso full g) he left x, label_right] at result
  exact result

end GI.Graph.Rooted.Pair
