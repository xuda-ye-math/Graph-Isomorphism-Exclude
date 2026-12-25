module

public import Isomorphism.First.Alternative.Short.Read.Write
public import GITheory.Bound.Cyclic.Wreath
public import GITheory.Bound.Cyclic.Paired

@[expose] public section

/-!
# Serializing the enlarged cosets

Each local denominator generator is placed at one block at a time.
The outer permutation is the identity. The original generator order
and representative are retained when the new rows are appended.
-/

namespace GI.RAM.QuarticProjection.Wide

open Formula First First.Image GI.Faithful
open GI.Faithful.Packet (row rows rowCodec rowsCodec)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}
    {A : ∀ a, Subgroup (Perm (s a))} {i : ∀ a, Fin (q a)}
    {x : ∀ a, A a} {l : ∀ a, List (A a)}

theorem single (hs : Num Γ s) (hq : Num Γ q) (hi : Num Γ (fun a => (i a).val))
    (hx : Scan.Table Γ (fun a => (x a).val)) :
    ShortRead.Row Γ (fun a => row (Wreath.singleMap (A a) _ (i a) (x a))) := by
  have h := Word.iteEq (Num.finIndex Γ q) (hi.liftFin q) (hx.liftFin q)
    ((Scan.Table.identity hs).liftFin q)
  refine ⟨Scan.Table.identity hq,h.congr ?_⟩
  intro z
  change _ = (Codec.permutation _).put
    (Pi.mulSingle (M := fun _ => A z.1) (i z.1) (x z.1) z.2).val
  by_cases e : z.2 = i z.1
  · rw [ite_eq_left (congrArg Fin.val e),e,Pi.mulSingle_eq_same]
  · rw [ite_eq_right (mt Fin.ext e),Pi.mulSingle_eq_of_ne e]
    rfl

def rowData {s q : ℕ} {A : Subgroup (Perm s)} (gs : List (Wreath A (Fin q))) :=
  gs.flatMap (fun g => (rowCodec s q).put (row g))

theorem block (hs : Num Γ s) (hq : Num Γ q) (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => (l a).map (A a).subtype)) :
    Word Γ (fun a => rowData ((l a).map (Wreath.singleMap (A a) _ (i a)))) := by
  let n := fun a => (l a).length
  have len : Num Γ n := Atom.Probe.count (l := l) (f := fun a => (A a).subtype) hl
  have letters := Atom.Probe.entries (l := l) (f := fun a => (A a).subtype) hl hs
  have data := single (A := fun z : Σ a, Fin (n a) => A z.1)
    (i := fun z => i z.1) (x := fun z => (l z.1).get z.2)
    (hs.liftFin n) (hq.liftFin n) (hi.liftFin n) letters
  apply (Restrict.flatMap_word (l := l)
    (f := fun a y => (rowCodec (s a) (q a)).put (row (Wreath.singleMap (A a) _ (i a) y)))
    len (data.write (hq.liftFin n))).congr
  intro a
  rw [rowData, List.flatMap_map]

theorem denominator (hs : Num Γ s) (hq : Num Γ q)
    (hl : PermList Γ (fun a => (l a).map (A a).subtype)) :
    Word Γ (fun a => rowData (Wreath.kerGenerators (q a) (l a))) := by
  have rows := block (A := fun z : Σ a, Fin (q a) => A z.1)
    (i := Sigma.snd) (l := fun z => l z.1) (hs.liftFin q) (hq.liftFin q)
    (Num.finIndex Γ q) (hl.liftFin q)
  apply (Word.tabulateFin hq (f := fun a j =>
    rowData ((l a).map (Wreath.singleMap (A a) _ j))) rows).congr
  intro a
  rw [Wreath.kerGenerators,rowData,List.flatMap_assoc,List.flatMap_def,
    List.finRange,List.map_ofFn]
  rfl

theorem enlarged {z : ∀ a, GeneratorCoset (Wreath (A a) (Fin (q a)))}
    (hq : Num Γ q) (hl : PermList Γ (fun a => (l a).map (A a).subtype))
    (h : ShortRead.Rows Γ (fun a => rows (z a)))
    (w : Word Γ (fun a => rowData (Wreath.kerGenerators (q a) (l a)))) :
    Word Γ (fun a => (rowsCodec (s a) (q a)).put
      (rows (Adjust.enlarge (Wreath.kerGenerators (q a) (l a)) (z a)))) := by
  have len := Atom.Probe.count (l := l) (f := fun a => (A a).subtype) hl
  have cnt := h.count.add (hq.mul len)
  have data := Restrict.flatMap_word (l := fun a => (rows (z a)).1)
    (f := fun a => (rowCodec (s a) (q a)).put) h.count
    (h.entries.write (hq.liftFin _))
  apply ((cnt.put.append (data.append w)).append (h.rep.write hq)).congr
  intro a
  simp only [rowsCodec, Codec.pair, Codec.list, rows, Adjust.enlarge, List.map_append,
    List.length_append, List.length_map, Wreath.kerGenerators_length, List.flatMap_append,
    List.flatMap_map, rowData]

end GI.RAM.QuarticProjection.Wide
