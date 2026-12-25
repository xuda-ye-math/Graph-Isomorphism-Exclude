module

public import GIMachine.First.Scan.Columns
public import GIMachine.First.Restrict.Compress
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# Extracting the compressed row action from a packet

The generator list is taken from the second permutations of the paired
columns. The optional-coset compressor is applied with an identity
representative. Its unchanged representative and tag are removed before
returning the counted list.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula Tables
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {gs : (a : α) → List (Perm (n a))}

theorem compressed_word (hn : Num Γ n)
    (hg : Word Γ (fun a => (Codec.permutation (n a)).list.put (gs a))) :
    Word Γ (fun a => (Codec.permutation (n a)).list.put (compressGenerators (gs a))) := by
  let r := fun a => some (GeneratorCoset.mk (gs a) (1 : Perm (n a)))
  have ident : Word Γ (fun a => (Codec.permutation (n a)).put 1) := Scan.Table.identity hn
  have cell := (Word.bit Γ true).append (hg.append ident)
  have result := Restrict.compact_word hn (r := r) cell
  apply (Restrict.before_word (result.drop (Num.const _ 1)) ident).congr
  intro a
  exact Restrict.before_append _ _

variable {t : α → Packet}

def generators (z : Packet) := z.body.1.map Prod.snd

def code (z : Packet) :=
  Codec.nat.put z.rows ++ (Codec.permutation z.rows).list.put (compressGenerators (generators z))

theorem rows_word (h : Word Γ (fun a => (t a).encode)) :
    Word Γ (fun a => (Codec.permutation (t a).rows).list.put (generators (t a))) := by
  have hs := Restrict.degree_num h
  have hx := Restrict.rows_num h
  have batch : Scan.Batch Γ (fun a => (t a).body.1) := Restrict.columns_word h
  have each := (batch.entries hs hx).right
  have cols := Restrict.flatMap_word (l := fun a => (t a).body.1)
    (f := fun a y => (Codec.permutation (t a).rows).put y.2) batch.count each
  apply (batch.count.put.append cols).congr
  intro a
  change _ = Codec.nat.put (generators (t a)).length ++
    (generators (t a)).flatMap (Codec.permutation (t a).rows).put
  rw [generators, List.length_map, List.flatMap_map]

theorem word : Word (Restrict.single Packet.encode) code := by
  have h := Restrict.input Packet.encode
  have degree := Restrict.rows_num (t := id) h
  exact degree.put.append (compressed_word degree (rows_word (t := id) h))

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (t : Packet) (u : State), high k u →
      RunsTo (P k) (u.set 0 t.encode) (u.set 0 (code t)) (A*(t.encode.length+1)^b) :=
  Restrict.single_program word

end GI.RAM.First.Image
