module

public import GIMachine.First.Wreath.Emit
public import GIMachine.First.Restrict.Assemble
public import GIMachine.First.Scan.Permutations
public import GIReduce.Vector.Affine.Assembly.Intersection

@[expose] public section

/-!
# Numbering a row of local permutations

A table for the outer permutation and one table per destination
block determine the entire numbered permutation. The formula also
works if either domain has size zero.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open GI.Faithful Formula

section One

variable {n q : ℕ} (z : Wreath (Perm n) (Fin q))

def bases := ((Codec.permutation n).vector q).put z.base

def entry (i j : ℕ) := Meet.image (n+1) (bases z) i j - 1

theorem entry_eq (i : Fin q) (j : Fin n) : entry z i.val j.val = (z.base i j).val := by
  let xs := List.ofFn z.base
  let k : Fin xs.length := i.cast List.length_ofFn.symm
  have h := Meet.image_eq _ (Codec.permutation n).put id
    (fun σ rest y => Meet.value_at σ y rest) Meet.skip_perm xs xs.length [] k j
  rw [List.append_nil] at h
  change Meet.image (n+1) (bases z) i.val j.val = (xs.get k j).val+1 at h
  rw [entry,h,Nat.add_sub_cancel]
  simp only [xs,k,List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast,Fin.eta]

theorem numbered_eq :
    Blocks.emit n q (Scan.value z.outer) (entry z) =
      (Codec.permutation (q+q*n)).put (Wreath.numbered q (MonoidHom.id _) z) :=
  Blocks.emit_eq (GI.Vector.Affine.Short.ambient n) z _ _
    (Scan.value_eq z.outer) (entry_eq z)

end One

variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    (z : ∀ a, Wreath (Perm (n a)) (Fin (q a)))

theorem numbered (hn : Num Γ n) (hq : Num Γ q)
    (ho : Scan.Table Γ (fun a => (z a).outer))
    (hb : Scan.Table (Γ.bindFin q) (fun b => (z b.1).base b.2)) :
    Scan.Table Γ (fun a => Wreath.numbered (q a) (MonoidHom.id _) (z a)) := by
  have hs : Word Γ (fun a => bases (z a)) :=
    Restrict.vector_word (c := fun a => Codec.permutation (n a))
      (f := fun a => (z a).base) hq hb
  have o : Num Γ.bind (fun b => Scan.value (z b.1).outer b.2) :=
    ((Word.field (Word.lift ho) ((Num.index Γ).add (Num.const _ 1))).sub (Num.const _ 1))
  have b := (Meet.image_num ((hn.add (Num.const _ 1)).lift.lift)
    hs.lift.lift o.lift (Num.index Γ.bind)).sub (Num.const _ 1)
  exact (Blocks.emit_word (o := fun a => Scan.value (z a).outer)
    (b := fun a => entry (z a)) hn hq o b).congr (fun a => numbered_eq (z a))

end GI.RAM.First.Quartic.Inflation.Affine.Seed
