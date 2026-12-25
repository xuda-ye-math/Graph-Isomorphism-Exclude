module

public import Isomorphism.First.Quartic.Ordinary.Pairs.Packet
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Segment

@[expose] public section

/-!
# Emitting a pure top request from the final normal slice

The top packet is the enlarged question. The auxiliary packet acts on
zero letters but preserves all outer permutations. In particular, the
left and right generator lists retain their original multiplicities.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful
open GI.Faithful.Packet (rowCodec rowsCodec)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}

private def blank {n m : ℕ} (z : Faithful.Row n m) : Faithful.Row 0 m :=
  (fun _ => 1, z.2)

private theorem blankRow {r : ∀ i, Faithful.Row (s i) (q i)} (h : ShortRead.Row Γ r) :
    ShortRead.Row Γ (fun i => blank (r i)) :=
  ⟨h.outer, First.Scan.Table.identity (Num.const _ 0)⟩

private theorem blankRows {r : ∀ i, Faithful.Rows (s i) (q i)}
    (hq : Num Γ q) (h : ShortRead.Rows Γ r) :
    Word Γ (fun i => (rowsCodec 0 (q i)).put (((r i).1.map blank), blank (r i).2)) := by
  have data := First.Restrict.flatMap_word (l := fun i => (r i).1)
    (f := fun i y => (rowCodec 0 (q i)).put (blank y)) h.count
    ((blankRow h.entries).write (hq.liftFin (fun i => (r i).1.length)))
  apply ((h.count.put.append data).append ((blankRow h.rep).write hq)).congr
  intro i
  simp only [rowsCodec, Codec.pair, Codec.list, List.length_map, List.flatMap_map]

variable {d : α → ℕ} {t : ∀ i, TopQuestion (d i)}

private theorem auxiliary (a : ∀ i, GeneratorCoset (t i).Source)
    (hq : Num Γ (fun i => (t i).q))
    (h : ShortRead.Rows Γ (fun i => Faithful.Packet.rows (a i))) :
    Word Γ (fun i => (rowsCodec (t i).pureTop.B.degree (t i).pureTop.q).put (Faithful.Packet.rows
      (((a i).project (t i).attach).project (t i).pureTop.second))) := by
  apply (blankRows hq h).congr
  intro i
  simp only [Faithful.Packet.rows, GeneratorCoset.project, List.map_map]
  erw [List.map_map, List.map_map]
  rfl

theorem pureTop (ht : Word Γ (fun i => (t i).packet.encode)) :
    Word Γ (fun i => (t i).pureTop.encode) := by
  have p := ShortRead.parseExact (p := fun i => (t i).packet) ht
  have a := auxiliary (t := t) (fun i => (t i).left) p.blocks p.left
  have b := auxiliary (t := t) (fun i => (t i).right) p.blocks p.right
  have e := First.Image.PermList.empty (Γ := Γ) (fun _ => 0)
  have w : Word Γ (fun i => (t i).pureTop.localPacket.encode) :=
    (Num.const Γ 0).put.append (p.blocks.put.append
      ((Word.append e (Word.append e e)).append (a.append b)))
  exact (ht.append w).congr fun i => by rw [Short.encode, (t i).same_packet]

theorem question {x : α → Sample} (hx : Given Γ x phase) (F : ∀ i, Ordinary.Frame (x i).j)
    (hl : At Γ x (fun i => ((F i).route (x i).hd).last)) :
    Word Γ (fun i => ShortRead.Second.question (x i).j.measure ((F i).question (x i).hd).pureTop) := by
  have p := ShortRead.parseExact (p := fun i => (x i).t.packet) hx.single
  have w := QuarticProjection.Inflation.segment_word (t := fun i => (x i).t)
    (fun i => ((F i).route (x i).hd).last) (fun i => ((F i).route (x i).hd).ascending) p hl
  exact hx.measure.put.append (pureTop (t := fun i => (F i).question (x i).hd) w)

end GI.Quartic.Large.Linear.Engine.Slices
