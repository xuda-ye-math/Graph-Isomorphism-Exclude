module

public import GIMachine.First.Atom.Lift.Result
public import GIMachine.First.Restrict.Read
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Fixed-width lists of pairs of permutation tables

Split at the end of a list of columns and project a prescribed prefix
of its second coordinate. The same parser works for the installed
kernel rows and for a generator list followed by a representative.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Pair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

theorem splitBatch (hn : Num Γ n) (l : ∀ i, List (Perm (n i) × Perm (n i)))
    (tail : α → Bits)
    (h : Word Γ (fun i => (Tables.Packet.columnCodec (n i) (n i)).list.put (l i) ++ tail i)) :
    Scan.Batch Γ l ∧ Word Γ tail := by
  have t : Word Γ tail :=
    (h.afterFields ((((hn.add hn).add (Num.const _ 2)).mul h.headField).add
      (Num.const _ 1))).congr fun i => Restrict.skips_pairs _ _ (l i) (tail i)
  exact ⟨(Restrict.before_word h t).congr (fun _ => Restrict.before_append _ _),t⟩

theorem firstBatch (hn : Num Γ n) (hm : ∀ i, 0 < m i)
    (l : ∀ i, Fin (m i) → List (Perm (n i) × Perm (n i)))
    (h : Word Γ (fun i => (Tables.Packet.columnCodec (n i) (n i)).list.list.put
      (List.ofFn (l i)))) :
    Scan.Batch Γ (fun i => l i ⟨0,hm i⟩) := by
  let c := fun i => (Tables.Packet.columnCodec (n i) (n i)).list
  refine (splitBatch hn _ (fun i => (List.ofFn (l i)).tail.flatMap (c i).put) ?_).1
  apply (h.afterFields (Num.const _ 1)).congr
  intro i
  have e := List.drop_eq_getElem_cons (show 0 < (List.ofFn (l i)).length by
    rw [List.length_ofFn]; exact hm i)
  rw [List.drop_zero,List.getElem_ofFn,List.drop_one] at e
  change afterFields (Codec.nat.put (List.ofFn (l i)).length ++
    (List.ofFn (l i)).flatMap (c i).put) 1 = _
  rw [Restrict.after_one,e,List.flatMap_cons,List.tail_cons]

theorem prefixSecond (hn : Num Γ n)
    {l : ∀ i, List (Perm (n i) × Perm (n i))} (h : Scan.Batch Γ l)
    (hm : Num Γ m) (hle : ∀ i, m i ≤ (l i).length) :
    PermList Γ (fun i => ((l i).map Prod.snd).take (m i)) := by
  let xs := fun i => (l i).take (m i)
  have len : Num Γ (fun i => (xs i).length) :=
    hm.congr fun i => (List.length_take_of_le (hle i)).symm
  simp_rw [← List.map_take]
  apply Atom.Probe.mapTables (l := xs) (fun _ => Prod.snd) len
  let k := fun i => (xs i).length
  let idx : ∀ z : Σ i, Fin (k i), Fin (l z.1).length :=
    fun z => ⟨z.2.val,z.2.isLt.trans_le (List.length_take_le' ..)⟩
  have read := ((h.liftFin k).get (hn.liftFin k) (hn.liftFin k)
    (i := idx) (Num.finIndex Γ k)).right
  apply Word.congr read
  intro z
  simp only [xs,idx,List.get_eq_getElem,List.getElem_take]

end GI.Quartic.OrdinaryRAM.Regular.Layers.Pair
