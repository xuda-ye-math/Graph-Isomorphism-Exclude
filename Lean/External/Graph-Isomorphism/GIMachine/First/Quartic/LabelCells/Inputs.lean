module

public import GIMachine.First.Listed.Packer
public import GIMachine.First.Listed.Merge.Word
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Quartic.Restriction.Request
public import GIMachine.First.Affine.Upper.Split
public import GIReduce.Table.Label.Names

@[expose] public section

/-!
# Preparing the ambient and scope generators

A zero-row table is sufficient for the ambient operand of a listed
intersection. The two generator lists on the wire determine this
packet and the compressed initial answers of both groups.
-/

namespace GI.RAM.First.Quartic.LabelCells

open GI.Faithful GI.Tables GI.RAM.Formula GI.RAM.First.Labels

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G)

def ambient := Tables.string R (RightAction.ofPerm (1 : G →* Perm 0)) (fun _ => 0) (fun _ => 0)

def blank (p : ℕ) (l : List (Perm p)) : Bits :=
  Codec.nat.put p ++ (Codec.nat.put 0 ++
    ((Packet.columnCodec p 0).list.put (l.map fun g => (g,1)) ++ Codec.nat.put 0))

theorem blank_eq : blank p (R.gens.map R.action) = ((ambient R).packet R).encode := by
  unfold blank
  rw [List.map_map]
  congr 3

theorem start_eq : Listed.wire R (Orbit.start R) = Meet.tag
    (some ⟨compressGenerators (R.gens.map R.action), 1⟩) := by
  change (Payload.cosetCodec p).option.put
    (some ⟨(Fibers.compress R R.gens).map R.action, R.action 1⟩) = _
  rw [Fibers.compress_map,map_one]
  rfl

section
variable {α : Type} {Γ : Context α} {n : α → ℕ} {l : (i : α) → List (Perm (n i))}
    {w : α → Bits}

theorem readData (hn : Num Γ n)
    (h : Word Γ (fun i => (Codec.permutation (n i)).list.put (l i) ++ w i)) :
    Image.PermList Γ l ∧ Word Γ w := by
  have rt : Word Γ w := (Affine.Upper.skip_word hn h).congr
    (fun i => Affine.Upper.skips (n i) (l i) (w i))
  exact ⟨(Restrict.before_word h rt).congr (fun _ => Restrict.before_append ..),rt⟩

theorem start_word (hn : Num Γ n) (hl : Image.PermList Γ l) :
    Word Γ (fun i => Meet.tag (some ⟨compressGenerators (l i), 1⟩)) :=
  (Word.bit _ true).append (Word.append (hl.compressed hn) (Scan.Table.identity hn))

theorem blank_word (hn : Num Γ n) (hl : Image.PermList Γ l) :
    Word Γ (fun i => blank (n i) (l i)) := by
  have entries : Word (Γ.bindFin (fun i => (l i).length)) (fun z =>
      (Packet.columnCodec (n z.1) 0).put ((l z.1).get z.2,1)) :=
    Word.append (hl.entries hn) (Scan.Table.identity (Num.const _ 0))
  have pairs := Restrict.flatMap_word (l := l) (f := fun i g =>
    (Packet.columnCodec (n i) 0).put (g,1)) hl.count entries
  have hz := (Num.const Γ 0).put
  apply (hn.put.append (hz.append ((hl.count.put.append pairs).append hz))).congr
  intro i
  simp only [blank,Codec.list,List.length_map,List.flatMap_map]

end

end GI.RAM.First.Quartic.LabelCells
