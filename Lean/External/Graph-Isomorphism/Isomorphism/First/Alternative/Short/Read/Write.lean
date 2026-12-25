module

public import Isomorphism.First.Alternative.Short.Read.Map

@[expose] public section

/-!
# Writing short packets from visible components

The output uses the original counted codecs for the vector of local
permutations and the generator list. Neither projection is compressed.
-/

namespace GI.RAM.ShortRead

open Formula
open Faithful.Packet (rowCodec rowsCodec)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}

theorem Row.write {r : ∀ a, Faithful.Row (s a) (q a)} (h : Row Γ r) (hq : Num Γ q) :
    Word Γ (fun a => (rowCodec (s a) (q a)).put (r a)) := by
  have count : Num Γ (fun a => (List.ofFn (r a).1).length) :=
    hq.congr (fun _ => List.length_ofFn.symm)
  have data := Word.tabulateFin hq (f := fun a i => (Codec.permutation (s a)).put ((r a).1 i))
    h.base
  have records : Word Γ (fun a =>
      (List.ofFn (r a).1).flatMap (Codec.permutation (s a)).put) := by
    apply data.congr
    intro a
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  exact (count.put.append records).append h.outer

theorem Rows.write {r : ∀ a, Faithful.Rows (s a) (q a)} (h : Rows Γ r) (hq : Num Γ q) :
    Word Γ (fun a => (rowsCodec (s a) (q a)).put (r a)) := by
  have data := First.Restrict.flatMap_word (l := fun a => (r a).1)
    (f := fun a => (rowCodec (s a) (q a)).put) h.count
    (h.entries.write (hq.liftFin (fun a => (r a).1.length)))
  exact (h.count.put.append data).append (h.rep.write hq)

theorem Packet.write {p : α → Faithful.Packet} (h : Packet Γ p) :
    Word Γ (fun a => (p a).encode) :=
  h.degree.put.append (h.blocks.put.append
    ((Word.append h.gens (Word.append h.rels h.lifts)).append
      ((h.left.write h.blocks).append (h.right.write h.blocks))))

end GI.RAM.ShortRead
