module

public import GIReduce.Graph.Rooted.Color

@[expose] public section

/-!
# The third packet and the return to the vertex action

The color reply already gives both the merged vertex permutation and
the permutation of the frontier. Its two columns determine the last
request without computing any inverses. The first column of the final
reply can be retained unchanged as the enlarged vertex action.
-/

namespace GI.Graph.Rooted.Picture

def edgePacket (p : Picture) (t u : Table) : Packet where
  p := p.next.oldDomain.size
  x := p.fresh.size * p.fresh.size
  count := t.count
  first := t.image
  second i := pairImage p.fresh.size (u.image i)
  color i := if p.adj (p.fresh.select (row p.fresh.size i))
      (p.fresh.select (col p.fresh.size i)) = 1 then 1 else 0

namespace Represents

noncomputable section

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k d : ℕ}
    {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)
    (hg : GammaHat d (liftGroup (stageGroup G R k)))

def edgeNumbers (s : Generators (colorGroup (stageGroup G R k))) :
    Numbering (edgeRequest hg s) := ⟨h.mergedIndex, square h.fresh.index⟩

theorem edge_color (t u : Table) (y z : frontier G R k) :
    (p.edgePacket t u).color (square h.fresh.index (y,z)).val = edgeString (y,z) := by
  classical
  simp only [edgePacket,h.fresh.size_eq,square_val,
    row_cell (h.fresh.index y).isLt (h.fresh.index z).isLt,
    col_cell (h.fresh.index y).isLt (h.fresh.index z).isLt,h.fresh.select_index,vertexLabel]
  by_cases a : G.Adj y.val z.val <;> simp [edgeString,bit,h.adj,a]

theorem edge_exact (s : Generators (colorGroup (stageGroup G R k))) {t u : Table}
    (ht : t.Tracks s.elems h.mergedIndex (fun g => pairRepresentation _ g.val))
    (hu : u.Tracks s.elems h.fresh.index (lastAction _)) :
    (p.edgePacket t u).Exact (h.edgeNumbers hg s).payload := by
  apply coordinates
  · change p.next.oldDomain.size = Nat.card (explored G R k ⊕ frontier G R k)
    rw [h.step.old.size_eq,Nat.card_congr (partition G R k)]
  · change p.fresh.size * p.fresh.size = Nat.card (frontier G R k × frontier G R k)
    rw [h.fresh.size_eq,Nat.card_prod]
  · exact ht
  · rintro i ⟨y,z⟩
    change pairImage p.fresh.size (u.image i.val) (square h.fresh.index (y,z)).val =
      (square h.fresh.index ((orderedPairs (lastAction (stageGroup G R k))).toPerm
        (s.elems.get i) (y,z))).val
    rw [h.fresh.size_eq,pairForward]
    exact pairImage_eq _ _ _ (hu.move i) y z
  · rintro ⟨y,z⟩
    exact h.edge_color t u y z

def enlarged (s : Generators (edgeGroup (stageGroup G R k))) :=
  s.onto (enlarge G R k) _ (layer_invariant G R k)

omit [Finite V] in
theorem retain (s : Generators (edgeGroup (stageGroup G R k))) {t : Table}
    (ht : t.Tracks s.elems h.mergedIndex (fun g => pairRepresentation _ g.val.val)) :
    t.Tracks (enlarged s).elems h.step.old.index (stageGroup G R (k+1)).subtype := by
  apply Table.Tracks.map
  refine ⟨ht.length,fun i x => ?_⟩
  obtain ⟨a,rfl⟩ := (partition G R k).surjective x
  let g := s.elems.get i
  change t.image i.val (h.step.old.index (partition G R k a)).val =
    (h.step.old.index (merge (filteredHom _ g) (partition G R k a))).val
  rw [merge,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact ht.move i a

end
end Represents
end GI.Graph.Rooted.Picture
