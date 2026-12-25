module

public import GIReduce.Graph.Rooted.Transport

@[expose] public section

/-!
# The first packet of a layer

The faithful column uses old vertices followed by flags. The other
column acts on ordered pairs of flags. Its color records equality of
the two endpoint labels in the ambient graph.
-/

namespace GI.Graph.Rooted.Picture

def equalPacket (p : Picture) (t : Table) : Packet where
  p := p.oldDomain.size + p.arcs.size
  x := p.arcs.size * p.arcs.size
  count := t.count + p.arcs.size * p.arcs.size
  first := p.above t
  second i := pairImage p.arcs.size (p.flagImage t i)
  color i := if p.target (row p.arcs.size i) = p.target (col p.arcs.size i) then 1 else 0

namespace Represents

noncomputable section

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k d : ℕ}
    {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)
    (hg : GammaHat d (liftGroup (stageGroup G R k))) (s : Generators (stageGroup G R k))

def equalNumbers : Numbering (endpointRequest hg (h.generators s)) :=
  ⟨join h.old.index h.arcs.index, square h.arcs.index⟩

theorem equal_color (t : Table) (f g : Flag G R k) :
    (p.equalPacket t).color (square h.arcs.index (f,g)).val = endpointString (f,g) := by
  classical
  simp only [equalPacket,h.arcs.size_eq,square_val,
    row_cell (h.arcs.index f).isLt (h.arcs.index g).isLt,
    col_cell (h.arcs.index f).isLt (h.arcs.index g).isLt,h.target]
  have e : label (endpoint f).val = label (endpoint g).val ↔ endpoint f = endpoint g :=
    (h.inj.comp Subtype.val_injective).eq_iff
  by_cases q : endpoint f = endpoint g <;> simp [e,q,endpointString,bit]

theorem equal_exact {t : Table} (ht : t.Tracks s.elems h.old.index (stageGroup G R k).subtype) :
    (p.equalPacket t).Exact (h.equalNumbers hg s).payload := by
  apply coordinates
  · change p.oldDomain.size + p.arcs.size = Nat.card (explored G R k ⊕ Flag G R k)
    rw [h.old.size_eq,h.arcs.size_eq,Nat.card_sum]
  · change p.arcs.size * p.arcs.size = Nat.card (Flag G R k × Flag G R k)
    rw [h.arcs.size_eq,Nat.card_prod]
  · refine ⟨?_,h.above ht⟩
    change t.count + p.arcs.size * p.arcs.size = (h.generators s).elems.length
    rw [ht.length,h.arcs.size_eq,h.generator_count]
  · rintro i ⟨f,g⟩
    change pairImage p.arcs.size (p.flagImage t i.val) (square h.arcs.index (f,g)).val =
      (square h.arcs.index ((orderedPairs (flags (stageGroup G R k))).toPerm
        ((h.generators s).elems.get i) (f,g))).val
    rw [h.arcs.size_eq,pairForward]
    exact pairImage_eq _ _ _ (h.flagImage ht i) f g
  · rintro ⟨f,g⟩
    exact h.equal_color t f g

end
end Represents
end GI.Graph.Rooted.Picture
