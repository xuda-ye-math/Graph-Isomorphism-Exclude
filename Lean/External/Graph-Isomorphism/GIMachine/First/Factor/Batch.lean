module

public import GIMachine.First.Factor.Lift

@[expose] public section

/-!
# Batched lifts and recompression of a full preimage

The first generator list is empty in the image for the lower
subgroup. The same formula handles both endpoint lists.
-/

namespace GI.RAM.First.Factor

open Formula GI.Tables Atom
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {s b : α → ℕ}
    {xs : ∀ a, Columns (s a) (b a)} {ys : ∀ a, List (Perm (b a))}

theorem lift_list (hs : Num Γ s) (hb : Num Γ b) (hx : Packed Γ xs)
    (hy : Image.PermList Γ ys) :
    Packed Γ (fun a => (ys a).map (lift (xs a))) := by
  let k := fun a => (ys a).length
  have each := lift_word (hs.liftFin k) (hb.liftFin k) (hx.liftFin k) (hy.entries hb)
  have all := Probe.mapTables (l := ys)
    (fun a y => encodeColumn (s a) (b a) (lift (xs a) y)) hy.count each
  apply Word.congr all
  intro a
  simp only [List.map_map,Function.comp_def]

theorem full_word (hs : Num Γ s) (hb : Num Γ b) (hx : Packed Γ xs)
    (hy : Image.PermList Γ ys) : Packed Γ (fun a => full (xs a) (ys a)) :=
  (lift_list hs hb hx hy).append (kernel_word hs hb hx)

theorem generators_word (hs : Num Γ s) (hb : Num Γ b) (hx : Scan.Batch Γ xs)
    (hy : Image.PermList Γ ys) :
    Scan.Batch Γ (fun a => generators (xs a) (ys a)) :=
  unpack_list hs hb ((full_word hs hb (pack_list hs hb hx) hy).compressed hs hb)

end GI.RAM.First.Factor
