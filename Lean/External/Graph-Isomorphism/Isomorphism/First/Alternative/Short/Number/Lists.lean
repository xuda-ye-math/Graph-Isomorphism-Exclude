module

public import Isomorphism.First.Alternative.Short.Number.Letters
public import Isomorphism.First.Alternative.Short.Read.Map
public import GIMachine.First.Atom.Strong.Search

@[expose] public section

/-!
# Ordered lists of single-coordinate letters and swaps

The two lists of base generators occupy consecutive segments. For a
kernel list the second segment is empty. Identity swaps and repeated
entries are retained until compression.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful First.Image

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)} {i : ∀ a, Fin (r a).q}

theorem finTables {n k : α → ℕ} (f : ∀ a, Fin (k a) → Perm (n a))
    (hk : Num Γ k) (hf : Scan.Table (Γ.bindFin k) (fun z => f z.1 z.2)) :
    PermList Γ (fun a => (List.finRange (k a)).map (f a)) := by
  apply PermList.build (hk.congr (fun _ => by rw [List.length_map,List.length_finRange]))
  apply (Word.tabulateFin hk (f := fun a j =>
    (Codec.permutation (n a)).put (f a j)) hf).congr
  intro a
  rw [List.flatMap_map,List.flatMap_def,← List.ofFn_eq_map]

namespace Shape

theorem swaps (h : Shape Γ r) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (List.finRange (r a).q).map
      (fun j => (r a).onSource (Wreath.blockMap ((r a).J.cover.group × (r a).B.group) _ (Equiv.swap (i a) j)))) := by
  let q := fun a => (r a).q
  have H := (h.liftFin q).swap (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (i := fun z => i z.1) (j := fun z => z.2)
    (hi.liftFin q) (Num.finIndex Γ q)
  exact finTables (n := fun a => (r a).sourceDegree) (k := q)
    (fun a j => (r a).onSource (Wreath.blockMap ((r a).J.cover.group × (r a).B.group) _ (Equiv.swap (i a) j)))
    h.blocks H

theorem leftLetters (h : Shape Γ r) (hi : Num Γ (fun a => (i a).val))
    {l : ∀ a, List (r a).J.cover.group}
    (hl : PermList Γ (fun a => (l a).map (r a).J.cover.group.subtype)) :
    PermList Γ (fun a => (l a).map (fun x => (r a).onSource
      (Wreath.singleMap ((r a).J.cover.group × (r a).B.group) _ (i a) (x,1)))) := by
  let k := fun a => (l a).length
  have count : Num Γ k := hl.count.congr fun _ => List.length_map _
  have row := mapped (l := l) (f := fun a => (r a).J.cover.group.subtype) h.top hl
  have H := (h.liftFin k).single (α := Σ a, Fin (k a)) (r := fun z => r z.1)
      (i := fun z => i z.1) (x := fun z => (l z.1).get z.2)
      (y := fun _ => 1) (hi.liftFin k) row (Scan.Table.identity (h.small.liftFin k))
  exact Atom.Probe.mapTables (l := l) (n := fun a => (r a).sourceDegree)
    (fun a x => (r a).onSource (Wreath.singleMap ((r a).J.cover.group × (r a).B.group) _ (i a) (x,1))) count H

theorem rightLetters (h : Shape Γ r) (hi : Num Γ (fun a => (i a).val))
    {l : ∀ a, List (r a).B.group}
    (hl : PermList Γ (fun a => (l a).map (r a).B.group.subtype)) :
    PermList Γ (fun a => (l a).map (fun y => (r a).onSource
      (Wreath.singleMap ((r a).J.cover.group × (r a).B.group) _ (i a) (1,y)))) := by
  let k := fun a => (l a).length
  have count : Num Γ k := hl.count.congr fun _ => List.length_map _
  have row := mapped (l := l) (f := fun a => (r a).B.group.subtype) h.small hl
  have H := (h.liftFin k).single (α := Σ a, Fin (k a)) (r := fun z => r z.1)
      (i := fun z => i z.1) (x := fun _ => 1)
      (y := fun z => (l z.1).get z.2) (hi.liftFin k) (Scan.Table.identity (h.top.liftFin k)) row
  exact Atom.Probe.mapTables (l := l) (n := fun a => (r a).sourceDegree)
    (fun a y => (r a).onSource (Wreath.singleMap ((r a).J.cover.group × (r a).B.group) _ (i a) (1,y))) count H

end Shape
end GI.RAM.ShortRead
