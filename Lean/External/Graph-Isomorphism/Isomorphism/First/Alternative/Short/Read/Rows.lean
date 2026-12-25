module

public import Isomorphism.First.Alternative.Short.Read.Fields

@[expose] public section

/-!
# Reading the two levels of a wreath row

A row starts with a counted vector of local permutations and ends in a
permutation of the blocks. In each coset the generator count excludes
the representative, which occupies one further complete row.
-/

namespace GI.RAM.ShortRead

open Formula
open Faithful.Packet (rowCodec rowsCodec)

def width (s q : ℕ) := (s+1)*q+1+(q+1)

theorem row_fields (s q : ℕ) : Fixed (rowCodec s q) (width s q) :=
  ((Fixed.permutation s).vector q).pair (Fixed.permutation q)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}

theorem width_num (hs : Num Γ s) (hq : Num Γ q) :
    Num Γ (fun a => width (s a) (q a)) :=
  (((hs.add (Num.const _ 1)).mul hq).add (Num.const _ 1)).add (hq.add (Num.const _ 1))

theorem readRow {r : ∀ a, Faithful.Row (s a) (q a)} (hs : Num Γ s) (hq : Num Γ q)
    (h : Word Γ (fun a => (rowCodec (s a) (q a)).put (r a))) : Row Γ r := by
  have vector := ((hs.add (Num.const _ 1)).mul hq).add (Num.const _ 1)
  obtain ⟨base, outer⟩ := Fixed.one (fun a => (Codec.permutation (s a)).vector (q a))
    (fun a => (Fixed.permutation (s a)).vector (q a)) vector
    (x := fun a => (r a).1) (tail := fun a => (Codec.permutation (q a)).put (r a).2) h
  have hb : First.Image.PermList Γ (fun a => List.ofFn (r a).1) := base
  let j := fun z : Σ a, Fin (q a) =>
    (⟨z.2.val, by simp⟩ : Fin (List.ofFn (r z.1).1).length)
  have hi := (hb.liftFin q).get (hs.liftFin q) (i := j) (Num.finIndex Γ q)
  refine ⟨outer, Word.congr hi ?_⟩
  intro z
  simp [List.get_eq_getElem, j]

theorem readRows {r : ∀ a, Faithful.Rows (s a) (q a)} {tail : α → Bits}
    (hs : Num Γ s) (hq : Num Γ q)
    (h : Word Γ (fun a => (rowsCodec (s a) (q a)).put (r a) ++ tail a)) :
    Rows Γ r ∧ Word Γ tail := by
  let c := fun a => rowCodec (s a) (q a)
  let xs := fun a => (r a).1
  let rep := fun a => (r a).2
  have hc : ∀ a, Fixed (c a) (width (s a) (q a)) := fun a => row_fields _ _
  have hk := width_num hs hq
  have split : Word Γ (fun a => (c a).list.put (xs a) ++ ((c a).put (rep a) ++ tail a)) :=
    h.congr (fun _ => List.append_assoc _ _ _)
  obtain ⟨gen, last⟩ := Fixed.counted c hc hk (xs := xs) split
  obtain ⟨hr, rest⟩ := Fixed.one c hc hk (x := rep) last
  have count : Num Γ (fun a => (xs a).length) := gen.headField.congr (fun _ => field_zero _ _)
  have entries := Fixed.entries c hc hk (xs := xs) gen
  let n := fun a => (xs a).length
  exact ⟨⟨count, readRow (hs.liftFin n) (hq.liftFin n) entries, readRow hs hq hr⟩, rest⟩

end GI.RAM.ShortRead
