module

public import GIMachine.Graph.Rooted.Responses
public import GIReduce.Graph.Controller.Widths

@[expose] public section

/-!
# Reading one adaptive layer from the service wires

The state invariant records a short list generating the full old
group. It permits every compressed answer, including an empty list
for a trivial group.
-/

namespace GI.Graph.Rooted.Picture.Represents

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k d w : ℕ}
    {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)
    (hg : GammaHat d (liftGroup (stageGroup G R k)))

def Valid (w x : ℕ) (data : Bits) : Prop :=
  ∃ s : Generators (stageGroup G R k), s.elems.length ≤ w*w ∧
    (firstTable p.oldDomain.size x data).Tracks s.elems h.old.index (stageGroup G R k).subtype

theorem equal_wire (s : Generators (stageGroup G R k)) {x : ℕ} {data : Bits}
    (ht : (firstTable p.oldDomain.size x data).Tracks s.elems h.old.index
      (stageGroup G R k).subtype) :
    (h.equalNumbers hg s).request.payload.encode = askEqual p x data := by
  rw [Numbering.request_payload]
  exact (h.equal_exact hg s ht).encode_eq.symm

theorem color_wire (s : Generators (stageGroup G R k))
    (r : Reply (endpointRequest hg (h.generators s))) :
    (h.colorNumbers hg r).request.payload.encode = askColor p ((h.equalNumbers hg s).output r) := by
  rw [Numbering.request_payload]
  apply Eq.symm
  apply Packet.Exact.encode_eq
  apply h.color_exact hg r
  apply first_tracks (h.equalNumbers hg s) r
  · change _ = Nat.card (explored G R k ⊕ Flag G R k)
    rw [h.old.size_eq,h.arcs.size_eq,Nat.card_sum]
  · change _ = Nat.card (Flag G R k × Flag G R k)
    rw [h.arcs.size_eq,Nat.card_prod]

theorem edge_wire (s : Generators (equalGroup (stageGroup G R k)))
    (r : Reply (colorRequest hg s)) :
    (h.edgeNumbers hg r).request.payload.encode = askEdge p ((h.colorNumbers hg s).output r) := by
  rw [Numbering.request_payload]
  apply Eq.symm
  apply Packet.Exact.encode_eq
  have hp : p.next.oldDomain.size = Nat.card (colorRequest hg s).P := by
    change _ = Nat.card (explored G R k ⊕ frontier G R k)
    rw [h.step.old.size_eq,Nat.card_congr (partition G R k)]
  have hx : p.fresh.size = Nat.card (colorRequest hg s).X := h.fresh.size_eq
  have e : (colorRequest hg s).action.toPerm = newAction (stageGroup G R k) :=
    RightAction.toPerm_ofPerm _
  have second := second_tracks (h.colorNumbers hg s) r hp hx
  rw [e] at second
  exact h.edge_exact hg r (first_tracks (h.colorNumbers hg s) r hp hx) second

theorem edge_valid (s : Generators (colorGroup (stageGroup G R k)))
    (r : Reply (edgeRequest hg s)) (hr : r.elems.length ≤ w*w) :
    h.step.Valid w (p.fresh.size * p.fresh.size) ((h.edgeNumbers hg s).output r) := by
  refine ⟨enlarged r,?_,h.retain r ?_⟩
  · change Generators (edgeGroup (stageGroup G R k)) at r
    change (r.elems.map _).length ≤ _
    rw [List.length_map]
    exact hr
  apply first_tracks (h.edgeNumbers hg s) r
  · change _ = Nat.card (explored G R k ⊕ frontier G R k)
    rw [h.step.old.size_eq,Nat.card_congr (partition G R k)]
  · change _ = Nat.card (frontier G R k × frontier G R k)
    rw [h.fresh.size_eq,Nat.card_prod]

variable (hw : 1 ≤ w) (hv : Nat.card V ≤ w)

include hw in
theorem equal_fits (ha : flagDegree G R k ≤ w)
    (s : Generators (stageGroup G R k)) (hs : s.elems.length ≤ w*w) :
    Fits w (h.equalNumbers hg s).request := by
  have hf : Nat.card (Flag G R k) ≤ w := by rw [flagDegree_eq] at ha; omega
  apply (Numbering.request_fits _).mpr
  refine ⟨ha,?_,?_,fun _ => (bit_le _).trans hw⟩
  · change Nat.card (Flag G R k × Flag G R k) ≤ _
    rw [Nat.card_prod]
    exact Nat.mul_le_mul hf hf
  · change (h.generators s).elems.length ≤ _
    rw [h.generator_count]
    exact Nat.add_le_add hs (Nat.mul_le_mul hf hf)

include hw hv in
theorem color_fits (s : Generators (equalGroup (stageGroup G R k)))
    (hs : s.elems.length ≤ w*w) : Fits w (h.colorNumbers hg s).request := by
  apply (Numbering.request_fits _).mpr
  constructor
  · change Nat.card (explored G R k ⊕ frontier G R k) ≤ _
    rw [Nat.card_congr (partition G R k), Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans hv
  · change Nat.card (frontier G R k) ≤ _
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans (hv.trans (Nat.le_mul_of_pos_right _ hw))
  · change (s.elems.map (pairHom _).rangeRestrict).length ≤ _
    rw [List.length_map]
    exact hs.trans (Nat.le_add_right _ _)
  · intro y
    exact (Set.ncard_le_card (G.neighborSet y.val)).trans hv

include hw hv in
theorem edge_fits (s : Generators (colorGroup (stageGroup G R k)))
    (hs : s.elems.length ≤ w*w) : Fits w (h.edgeNumbers hg s).request := by
  apply (Numbering.request_fits _).mpr
  refine ⟨?_,?_,hs.trans (Nat.le_add_right _ _),fun _ => (bit_le _).trans hw⟩
  · change Nat.card (explored G R k ⊕ frontier G R k) ≤ _
    rw [Nat.card_congr (partition G R k), Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans hv
  · change Nat.card (frontier G R k × frontier G R k) ≤ _
    rw [Nat.card_prod,Nat.card_coe_set_eq]
    exact Nat.mul_le_mul ((Set.ncard_le_card _).trans hv) ((Set.ncard_le_card _).trans hv)

end GI.Graph.Rooted.Picture.Represents
