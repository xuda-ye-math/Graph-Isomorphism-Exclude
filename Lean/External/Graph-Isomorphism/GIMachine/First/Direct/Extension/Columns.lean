module

public import GIMachine.First.Atom.Probe.Tables
public import GIMachine.First.Direct.Extension.Row

@[expose] public section

/-!
# Reading and writing columns in one common order

The index list may consist of hidden group elements. Each column is
handled through its list of visible images. The common indexing keeps
the two projections synchronized even when either list has repetitions.
-/

noncomputable section

namespace GI.RAM.First.Direct.Extension

open Formula Image GI.Tables
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {s n : α → ℕ}
    {xs ys : ∀ i, Tables.Columns (s i) (n i)}

theorem left (hs : Num Γ s) (hn : Num Γ n) (h : Scan.Batch Γ xs) :
    PermList Γ (fun i => (xs i).map Prod.fst) :=
  Atom.Probe.mapTables (l := xs) (fun _ g => g.1) h.count (h.entries hs hn).left

theorem right (hs : Num Γ s) (hn : Num Γ n) (h : Scan.Batch Γ xs) :
    PermList Γ (fun i => (xs i).map Prod.snd) :=
  Atom.Probe.mapTables (l := xs) (fun _ g => g.2) h.count (h.entries hs hn).right

theorem append (hx : Scan.Batch Γ xs) (hy : Scan.Batch Γ ys) :
    Scan.Batch Γ (fun i => xs i ++ ys i) := by
  apply ((hx.count.add hy.count).put.append (hx.data.append hy.data)).congr
  intro i
  change _ = Codec.nat.put (xs i ++ ys i).length ++
    (xs i ++ ys i).flatMap (Tables.Packet.columnCodec (s i) (n i)).put
  rw [List.length_append,List.flatMap_append]

variable {B : α → Type} (l : ∀ i, List (B i))
    (f : ∀ i, B i → Perm (s i)) (g : ∀ i, B i → Perm (n i))

theorem paired (hs : Num Γ s) (hn : Num Γ n)
    (hf : PermList Γ (fun i => (l i).map (f i)))
    (hg : PermList Γ (fun i => (l i).map (g i))) :
    Scan.Batch Γ (fun i => (l i).map (fun z => (f i z,g i z))) := by
  have hl := Atom.Probe.count (l := l) (f := f) hf
  have first := Atom.Probe.entries (l := l) (f := f) hf hs
  have second := Atom.Probe.entries (l := l) (f := g) hg hn
  let c := fun i z => (Tables.Packet.columnCodec (s i) (n i)).put (f i z,g i z)
  have body := Restrict.flatMap_word (l := l) (f := c) hl (Word.append first second)
  apply (hl.put.append body).congr
  intro i
  let p := fun z => (f i z,g i z)
  change _ = Codec.nat.put ((l i).map p).length ++
    ((l i).map p).flatMap (Tables.Packet.columnCodec (s i) (n i)).put
  rw [List.length_map,List.flatMap_map]

theorem withIdentity (hs : Num Γ s) (hn : Num Γ n)
    (hf : PermList Γ (fun i => (l i).map (f i))) :
    Scan.Batch Γ (fun i => (l i).map (fun z => (f i z,(1 : Perm (n i))))) := by
  have hl := Atom.Probe.count (l := l) (f := f) hf
  exact paired l f (fun _ _ => 1) hs hn hf
    (Atom.Probe.mapTables (l := l) (fun _ _ => 1) hl
      ((Scan.Table.identity hn).liftFin fun i => (l i).length))

end GI.RAM.First.Direct.Extension
