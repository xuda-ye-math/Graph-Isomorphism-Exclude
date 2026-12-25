module

public import GIMachine.Graph.Rooted.Expressions.Transport
public import GIMachine.Graph.Rooted.Packet.Word
public import GIReduce.Graph.Rooted.Edge

@[expose] public section

/-!
# Finite-bit formulas for all three requests of a rooted layer

The equality request transports flags. The color request lifts each
returned action to the merged vertices using one representative flag
per endpoint. The edge request uses the returned frontier action on
ordered pairs. The compiler writes the complete encoded request in
each case, including the generator count and both permutation headers.
-/

namespace GI.Graph.Rooted.Picture.Computable

open GI.RAM.Formula

variable {α : Type} {Γ : Context α} {p : α → Picture} {t v : α → Table}
variable {u : α → ℕ → ℕ} {i : α → ℕ}

private theorem equal_action (h : Picture.Computable Γ p) (ht : Table.Computable Γ t) :
    Num Γ.bind.bind (fun z => ((p z.1.1).equalPacket (t z.1.1)).second z.1.2 z.2) := by
  have index := Num.index Γ
  have images := h.lift.lift.lift.flagImage ht.lift.lift.lift index.lift.lift
    (Num.index Γ.bind.bind)
  exact pairImage_num h.arcs.size.lift.lift
    (u := fun z => (p z.1.1).flagImage (t z.1.1) z.1.2) images (Num.index Γ.bind)

private theorem equal_colors (h : Picture.Computable Γ p) (t : α → Table) :
    Num Γ.bind (fun z => ((p z.1).equalPacket (t z.1)).color z.2) := by
  have size := h.arcs.size.lift
  have idx := Num.index Γ
  have a := h.lift.target (row_num size idx)
  have b := h.lift.target (col_num size idx)
  exact Num.iteEq a b (Num.const _ 1) (Num.const _ 0)

theorem equalPacket (h : Picture.Computable Γ p) (ht : Table.Computable Γ t) :
    Word Γ (fun x => ((p x).equalPacket (t x)).encode) := by
  have size := h.arcs.size
  have square := size.mul size
  have first := h.lift.lift.above ht.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  exact Packet.word (a := fun x => (p x).equalPacket (t x))
    (h.oldDomain.size.add size) square (ht.count.add square) first
    (h.equal_action ht) (h.equal_colors t)

theorem newLabel (h : Picture.Computable Γ p) (hu : Num Γ.bind (fun z => u z.1 z.2))
    (hi : Num Γ i) : Num Γ (fun x => (p x).newLabel (u x) (i x)) := by
  have size := h.oldDomain.size
  exact h.target ((hu.subst (size.add (h.representative hi))).sub size)

theorem classImage (h : Picture.Computable Γ p) (hu : Num Γ.bind (fun z => u z.1 z.2))
    (hi : Num Γ i) : Num Γ (fun x => (p x).classImage (u x) (i x)) :=
  h.fresh.rank (h.newLabel (u := u) hu (h.fresh.select hi))

theorem mergedImage (h : Picture.Computable Γ p) (hu : Num Γ.bind (fun z => u z.1 z.2))
    (hi : Num Γ i) : Num Γ (fun x => (p x).mergedImage (u x) (i x)) := by
  have j := h.next.oldDomain.select hi
  have old := h.oldDomain.select (hu.subst (h.oldDomain.rank j))
  have new := h.newLabel (u := u) hu j
  exact h.next.oldDomain.rank (Num.iteEq (h.old j) (Num.const _ 1) old new)

theorem colorPacket (h : Picture.Computable Γ p) (ht : Table.Computable Γ t) :
    Word Γ (fun x => ((p x).colorPacket (t x)).encode) := by
  have i := Num.index Γ
  have j := Num.index Γ.bind
  let action := fun z : (α × ℕ) × ℕ => (t z.1.1).image z.1.2
  have images := ht.lift.lift.row i.lift
  have first := h.lift.lift.mergedImage (u := action) images j
  have second := h.lift.lift.classImage (u := action) images j
  have colors := (h.lift.neighbors (h.lift.fresh.select i)).size
  exact Packet.word (a := fun x => (p x).colorPacket (t x))
    h.next.oldDomain.size h.fresh.size ht.count first second colors

theorem edgePacket (h : Picture.Computable Γ p)
    (ht : Table.Computable Γ t) (hv : Table.Computable Γ v) :
    Word Γ (fun x => ((p x).edgePacket (t x) (v x)).encode) := by
  have size := h.fresh.size
  have i := Num.index Γ
  have j := Num.index Γ.bind
  have second := pairImage_num size.lift.lift (u := fun z => (v z.1.1).image z.1.2)
    (hv.lift.lift.row i.lift) j
  have a := h.lift.fresh.select (row_num size.lift i)
  have b := h.lift.fresh.select (col_num size.lift i)
  have one := Num.const Γ.bind 1
  have colors := Num.iteEq (h.lift.adj a b) one one (Num.const _ 0)
  exact Packet.word (a := fun x => (p x).edgePacket (t x) (v x))
    h.next.oldDomain.size (size.mul size) ht.count ht.entries second colors

end GI.Graph.Rooted.Picture.Computable
