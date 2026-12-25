module

public import GIReduce.Graph.Rooted.Endpoint

@[expose] public section

/-!
# The second packet of a layer

For a new vertex, follow a single incident flag through the first
column of the first reply. Stabilization of endpoint equality makes
the resulting vertex independent of the representative. The faithful
permutation is already numbered in the next layer's vertex order.
-/

namespace GI.Graph.Rooted.Picture

def newLabel (p : Picture) (u : ℕ → ℕ) (j : ℕ) : ℕ :=
  p.target (u (p.oldDomain.size + p.representative j) - p.oldDomain.size)

def classImage (p : Picture) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  p.fresh.rank (p.newLabel u (p.fresh.select i))

def mergedImage (p : Picture) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  let j := p.next.oldDomain.select i
  p.next.oldDomain.rank
    (if p.old j = 1 then p.oldDomain.select (u (p.oldDomain.rank j)) else p.newLabel u j)

def colorPacket (p : Picture) (t : Table) : Packet where
  p := p.next.oldDomain.size
  x := p.fresh.size
  count := t.count
  first i := p.mergedImage (t.image i)
  second i := p.classImage (t.image i)
  color i := (p.neighbors (p.fresh.select i)).size

namespace Represents

noncomputable section

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k d : ℕ}
    {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)
    (hg : GammaHat d (liftGroup (stageGroup G R k)))

def mergedIndex :
    (explored G R k ⊕ frontier G R k) ≃ Fin (Nat.card (explored G R k ⊕ frontier G R k)) :=
  ((partition G R k).trans h.step.old.index).trans
    (finCongr (Nat.card_congr (partition G R k)).symm)

omit [Finite V] in
theorem mergedIndex_val (x : explored G R k ⊕ frontier G R k) :
    (h.mergedIndex x).val = (h.step.old.index (partition G R k x)).val := rfl

def colorNumbers (s : Generators (equalGroup (stageGroup G R k))) :
    Numbering (colorRequest hg s) :=
  ⟨h.mergedIndex, h.fresh.index⟩

variable {u : ℕ → ℕ} {g : equalGroup (stageGroup G R k)}
    (hu : ∀ x, u (join h.old.index h.arcs.index x).val =
      (join h.old.index h.arcs.index (liftRepresentation _ g.val x)).val)

include hu in
theorem newLabel (y : frontier G R k) :
    p.newLabel u (label y.val) = label (classAction _ g y).val := by
  obtain ⟨f,hf,he⟩ := h.representative y
  have e := hu (.inr f)
  change u (Nat.card (explored G R k) + (h.arcs.index f).val) =
    Nat.card (explored G R k) + (h.arcs.index (flags _ g.val f)).val at e
  rw [Picture.newLabel,he,h.old.size_eq,e,Nat.add_sub_cancel_left,h.target,
    ← classAction_apply _ g f,hf]

include hu in
theorem classImage (y : frontier G R k) :
    p.classImage u (h.fresh.index y).val = (h.fresh.index (classAction _ g y)).val := by
  rw [Picture.classImage,h.fresh.select_index,vertexLabel,h.newLabel hu]
  rfl

include hu in
theorem mergedImage (x : explored G R k ⊕ frontier G R k) :
    p.mergedImage u (h.mergedIndex x).val =
      (h.mergedIndex (pairRepresentation _ ((pairHom _).rangeRestrict g) x)).val := by
  unfold Picture.mergedImage
  rw [h.mergedIndex_val,h.step.old.select_index]
  rcases x with a | y
  · have e : u (h.old.index a).val = (h.old.index ((base _ g.val).val a)).val :=
      hu (.inl a)
    change p.next.oldDomain.rank (if p.old (label a.val) = 1 then
      p.oldDomain.select (u (h.old.index a).val) else _) = _
    rw [ite_eq_left ((h.old_iff _).mpr a.property),e,h.old.select_index]
    rfl
  · change p.next.oldDomain.rank (if p.old (label y.val) = 1 then _
      else p.newLabel u (label y.val)) = _
    rw [ite_eq_right ((h.old_iff _).not.mpr y.property.2),h.newLabel hu]
    rfl

theorem color_exact (s : Generators (equalGroup (stageGroup G R k))) {t : Table}
    (ht : t.Tracks s.elems (join h.old.index h.arcs.index)
      (fun g => liftRepresentation _ g.val)) :
    (p.colorPacket t).Exact (h.colorNumbers hg s).payload := by
  apply coordinates
  · change p.next.oldDomain.size = Nat.card (explored G R k ⊕ frontier G R k)
    rw [h.step.old.size_eq,Nat.card_congr (partition G R k)]
  · exact h.fresh.size_eq
  · apply Table.Tracks.map
    exact ⟨ht.length,fun i => h.mergedImage (ht.move i)⟩
  · intro i y
    let B := pairHom (stageGroup G R k)
    change Fin (s.elems.map B.rangeRestrict).length at i
    change p.classImage (t.image i.val) (h.fresh.index y).val =
      (h.fresh.index ((RightAction.ofPerm (newAction _)).toPerm
        ((s.elems.map B.rangeRestrict).get i) y)).val
    rw [RightAction.toPerm_ofPerm,List.get_eq_getElem,List.getElem_map]
    exact h.classImage (ht.move ⟨i.val,by simpa using i.isLt⟩) y
  · intro y
    change ↥(frontier G R k) at y
    change (p.neighbors (p.fresh.select (h.fresh.index y).val)).size = color G y.val
    rw [h.fresh.select_index,vertexLabel,h.degree]

end
end Represents
end GI.Graph.Rooted.Picture
