module

public import Isomorphism.First.Quartic.Ordinary.LayerPair.Columns
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Lift.Action
public import Isomorphism.First.Alternative.Short.Compress.Read

@[expose] public section

/-!
# Adjacent permutations and block permutations

The row interface stores two permutations per entry. The lifting
program uses one permutation of the disjoint union. Both changes of
format preserve the position of every entry, even for empty domains.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {r : ∀ i, Perm (n i) × Perm (n i)}
    {l : ∀ i, List (Perm (n i) × Perm (n i))}

def adjacent {n : ℕ} (l : List (Perm n × Perm n)) (r : Perm n × Perm n) :=
  (Tables.Packet.columnCodec n n).list.put l ++ (Tables.Packet.columnCodec n n).put r

def joined {n : ℕ} (l : List (Perm n × Perm n)) (r : Perm n × Perm n) :=
  (Codec.permutation (n+n)).list.put (l.map (Lift.block n n)) ++
    (Codec.permutation (n+n)).put (Lift.block n n r)

theorem unpack (hn : Num Γ n) (h : Word Γ (fun i => adjacent (l i) (r i))) :
    Scan.Batch Γ l ∧ Scan.Record Γ r := by
  obtain ⟨hl,hr⟩ := splitBatch hn l (fun i => (Tables.Packet.columnCodec (n i) (n i)).put
    (r i)) h
  have h₂ : Scan.Table Γ (fun i => (r i).2) := by
    apply (hr.afterFields (hn.add (Num.const _ 1))).congr
    exact fun i => Restrict.after_perm (r i).1 _ 0
  exact ⟨hl,(Restrict.before_word hr h₂).congr fun _ => Restrict.before_append _ _,h₂⟩

theorem join (hn : Num Γ n) (h : Scan.Record Γ r) :
    Scan.Table Γ (fun i => Lift.block (n i) (n i) (r i)) :=
  Atom.Pointwise.join_table hn hn h.left h.right
    (fun i => Lift.left (r i)) (fun i => Lift.right (r i))

theorem separate (hn : Num Γ n)
    (h : Scan.Table Γ (fun i => Lift.block (n i) (n i) (r i))) :
    Scan.Record Γ r := by
  refine ⟨Atom.Pointwise.left_table (m := n) hn h (fun i => Lift.left (r i)),?_⟩
  have idx : Num (Γ.bindFin n) (fun z => (Fin.natAdd (n z.1) z.2).val) :=
    (hn.liftFin n).add (Num.finIndex Γ n)
  have v := (h.liftFin n).apply (j := fun z => Fin.natAdd (n z.1) z.2) idx
  apply Scan.table hn
  apply (v.sub (hn.liftFin n)).congr
  intro z
  rw [Lift.right,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem combine (hn : Num Γ n) (h : Word Γ (fun i => adjacent (l i) (r i))) :
    Word Γ (fun i => joined (l i) (r i)) := by
  obtain ⟨hl,hr⟩ := unpack hn h
  let k := fun i => (l i).length
  have tables := Atom.Probe.mapTables (l := l) (fun i => Lift.block (n i) (n i)) hl.count
    (join (hn.liftFin k) (hl.entries hn hn))
  exact Word.append tables (join hn hr)

theorem expand (hn : Num Γ n) (h : Word Γ (fun i => joined (l i) (r i))) :
    Word Γ (fun i => adjacent (l i) (r i)) := by
  let u := fun i => ⇑(Lift.block (n i) (n i))
  obtain ⟨hl,hr⟩ := FourLists.split_list (hn.add hn) (fun i => (l i).map (u i))
    (fun i => (Codec.permutation (n i+n i)).put (u i (r i))) h
  let k := fun i => (l i).length
  have len := Atom.Probe.count (l := l) (f := u) hl
  have table := separate (r := fun z : Σ i, Fin (k i) => (l z.1).get z.2)
    (hn.liftFin k) (Atom.Probe.entries (l := l) (f := u) hl (hn.add hn))
  have cols : Scan.Batch Γ l := Atom.Lift.pack hn hn
    (Atom.Probe.mapTables (l := l) (fun _ => Prod.fst) len table.left)
    (Atom.Probe.mapTables (l := l) (fun _ => Prod.snd) len table.right)
  exact Word.append cols (separate (r := r) hn hr).word

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
