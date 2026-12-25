module

public import GIMachine.First.Image.Extract
public import GIMachine.First.Seed.Projection
public import GIReduce.Table.Orbit.Combine

@[expose] public section

/-!
# The first operand of the final conjunction

Compress the faithful columns of the saved adjusted table. The
identity representative and these generators form the full subgroup
operand required even for an empty list of row orbits.
-/

namespace GI.RAM.First.Affine.Upper

open GI.Tables Formula

noncomputable def seed (x : Packet) :=
  (Faithful.Payload.cosetCodec x.degree).option.put
    (some ⟨compressGenerators (x.body.1.map Prod.fst),1⟩)

variable {α : Type} {Γ : Context α} {t : α → Packet}

theorem firsts (h : Word Γ (fun i => (t i).encode)) :
    Word Γ (fun i => (Codec.permutation (t i).degree).list.put ((t i).body.1.map Prod.fst)) := by
  have hs := Restrict.degree_num h
  have hx := Restrict.rows_num h
  have batch : Scan.Batch Γ (fun i => (t i).body.1) := Restrict.columns_word h
  have cols := Restrict.flatMap_word (l := fun i => (t i).body.1)
    (f := fun i y => (Codec.permutation (t i).degree).put y.1)
    batch.count (batch.entries hs hx).left
  apply (batch.count.put.append cols).congr
  intro i
  change _ = Codec.nat.put ((t i).body.1.map Prod.fst).length ++
    ((t i).body.1.map Prod.fst).flatMap (Codec.permutation (t i).degree).put
  rw [List.length_map, List.flatMap_map]

theorem seed_word (h : Word Γ (fun i => (t i).encode)) : Word Γ (fun i => seed (t i)) := by
  have hs := Restrict.degree_num h
  have gs := Image.compressed_word hs (firsts h)
  exact (Word.bit _ true).append (gs.append (Scan.Table.identity hs))

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G)

theorem seed_eq {m : ℕ} (l : Columns p m) (c : Matrix p m)
    (he : l.map Prod.fst = R.gens.map R.action) :
    seed ⟨p,m,l,c⟩ = (Faithful.Payload.cosetCodec p).option.put
      ((Orbit.start R).map (GeneratorCoset.project R.action)) := by
  change (Faithful.Payload.cosetCodec p).option.put
      (some ⟨compressGenerators (l.map Prod.fst),1⟩) =
    (Faithful.Payload.cosetCodec p).option.put
      (some ⟨(Fibers.compress R R.gens).map R.action,R.action 1⟩)
  rw [he, Fibers.compress_map, map_one]

end GI.RAM.First.Affine.Upper
