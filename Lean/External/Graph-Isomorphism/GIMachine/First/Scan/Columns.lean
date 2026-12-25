module

public import GIMachine.First.Scan.Permutations

@[expose] public section

/-!
# Reading a pair and forming a list of products

The two domains may have unrelated dimensions. Each product is emitted
in the public pair codec, retaining the generator order and duplicates.
-/

namespace GI.RAM.First.Scan

open Formula Tables Graph.Rooted.Packet

variable {α : Type} {Γ : Context α} {s q : α → ℕ}
    {r t : (a : α) → Pair (s a) (q a)} {xs : (a : α) → Columns (s a) (q a)}

structure Record (Γ : Context α) {s q : α → ℕ} (r : (a : α) → Pair (s a) (q a)) : Prop where
  left : Table Γ (fun a => (r a).1)
  right : Table Γ (fun a => (r a).2)

def Batch (Γ : Context α) {s q : α → ℕ} (xs : (a : α) → Columns (s a) (q a)) :=
  Word Γ (fun a => (Tables.Packet.columnCodec (s a) (q a)).list.put (xs a))

namespace Record

theorem identity (hs : Num Γ s) (hq : Num Γ q) :
    Record Γ (fun a => (1 : Pair (s a) (q a))) := ⟨Table.identity hs,Table.identity hq⟩

theorem liftFin (h : Record Γ r) (n : α → ℕ) :
    Record (Γ.bindFin n) (fun z => r z.1) := ⟨h.left.liftFin n,h.right.liftFin n⟩

theorem mul (hr : Record Γ r) (ht : Record Γ t) (hs : Num Γ s) (hq : Num Γ q) :
    Record Γ (fun a => r a * t a) :=
  ⟨hr.left.mul ht.left hs,hr.right.mul ht.right hq⟩

theorem inv (hr : Record Γ r) (hs : Num Γ s) (hq : Num Γ q) :
    Record Γ (fun a => (r a)⁻¹) := ⟨hr.left.inv hs,hr.right.inv hq⟩

theorem word (hr : Record Γ r) :
    Word Γ (fun a => (Tables.Packet.columnCodec (s a) (q a)).put (r a)) :=
  Word.append hr.left hr.right

end Record

namespace Batch

theorem count (h : Batch Γ xs) : Num Γ (fun a => (xs a).length) :=
  (Word.headField h).congr (fun a => readCount_eq (xs a))

theorem liftFin (h : Batch Γ xs) (n : α → ℕ) :
    Batch (Γ.bindFin n) (fun z => xs z.1) := Word.liftFin h n

theorem get (h : Batch Γ xs) (hs : Num Γ s) (hq : Num Γ q)
    {i : (a : α) → Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Record Γ (fun a => (xs a).get (i a)) := by
  constructor
  · apply table hs
    have e := readFirst_num (hs.liftFin s) (hq.liftFin s) (Word.liftFin h s) (hi.liftFin s)
      (Num.finIndex Γ s)
    exact e.congr (fun z => readFirst_eq (xs z.1) (i z.1) z.2)
  · apply table hq
    have e := readSecond_num (hs.liftFin q) (hq.liftFin q) (Word.liftFin h q) (hi.liftFin q)
      (Num.finIndex Γ q)
    exact e.congr (fun z => readSecond_eq (xs z.1) (i z.1) z.2)

theorem entries (h : Batch Γ xs) (hs : Num Γ s) (hq : Num Γ q) :
    Record (Γ.bindFin fun a => (xs a).length) (fun z => (xs z.1).get z.2) := by
  let n := fun a => (xs a).length
  exact (h.liftFin n).get (hs.liftFin n) (hq.liftFin n) (i := Sigma.snd) (Num.finIndex Γ n)

theorem data (h : Batch Γ xs) :
    Word Γ (fun a => (xs a).flatMap (Tables.Packet.columnCodec (s a) (q a)).put) :=
  (Word.afterFields h (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem products (h : Batch Γ xs) (hs : Num Γ s) (hq : Num Γ q) (hr : Record Γ r) :
    Word Γ (fun a => ((Sift.letters (xs a)).map (r a * ·)).flatMap
      (Tables.Packet.columnCodec (s a) (q a)).put) := by
  let n := fun a => (xs a).length
  let c := fun a => (Tables.Packet.columnCodec (s a) (q a)).put
  have x := h.entries hs hq
  have y := hr.liftFin n
  have pos := y.mul x (hs.liftFin n) (hq.liftFin n)
  have neg := y.mul (x.inv (hs.liftFin n) (hq.liftFin n)) (hs.liftFin n) (hq.liftFin n)
  have f := Restrict.flatMap_word (l := xs) (f := fun a z => c a (r a * z)) h.count pos.word
  have g := Restrict.flatMap_word (l := xs) (f := fun a z => c a (r a * z⁻¹)) h.count neg.word
  apply (f.append g).congr
  intro a
  simp only [Sift.letters, List.flatMap_map, List.flatMap_append, c]

theorem expanded {gs : (a : α) → Columns (s a) (q a)}
    (h : Batch Γ xs) (hg : Batch Γ gs) (hs : Num Γ s) (hq : Num Γ q) :
    Batch Γ (fun a => Sift.expand (gs a) (xs a)) := by
  let n := fun a => (xs a).length
  let c := fun a => (Tables.Packet.columnCodec (s a) (q a)).put
  have one := (hg.liftFin n).products (hs.liftFin n) (hq.liftFin n) (h.entries hs hq)
  have terms := Restrict.flatMap_word (l := xs)
    (f := fun a r => ((Sift.letters (gs a)).map (r * ·)).flatMap (c a)) h.count one
  have len := h.count.mul ((Num.const _ 1).add ((Num.const _ 2).mul hg.count))
  apply (len.put.append (h.data.append terms)).congr
  intro a
  change _ = Codec.nat.put (Sift.expand (gs a) (xs a)).length ++
    (Sift.expand (gs a) (xs a)).flatMap (c a)
  rw [Sift.expand_length]
  simp only [Sift.expand, List.flatMap_append, List.flatMap_assoc, c]

end Batch

end GI.RAM.First.Scan
