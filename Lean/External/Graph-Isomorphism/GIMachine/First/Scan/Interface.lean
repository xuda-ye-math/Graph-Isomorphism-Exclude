module

public import GITheory.Table.Block.Image
public import GIReduce.Table.Encoding
public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Capped permutation-image search on numbered columns

Every retained representative is returned in both original coordinates.
A failure is the absent option, distinct from a present empty list.
-/

namespace GI.RAM.First.Scan

open GI.Tables
open GI.Faithful (Perm)

variable {G : Type} [Group G] {s q : ℕ} (ρ : RightAction G (Fin q))
    (v : G →* Perm s) (gs : List G) (cap : ℕ)

def input :=
  Codec.nat.put cap ++ (Codec.nat.put s ++ (Codec.nat.put q ++
    (Packet.columnCodec s q).list.put (gs.map (v.prod ρ.toPerm))))

def output :=
  (Packet.columnCodec s q).list.option.put
    ((Image.list ρ gs cap).map (fun xs => xs.map (v.prod ρ.toPerm)))

structure Routine where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {s q : ℕ} (ρ : RightAction G (Fin q))
    (v : G →* Perm s) (gs : List G) (cap : ℕ) (u : State), low u → high k u →
    RunsTo (program k) (u.set 0 (input ρ v gs cap)) (u.set 0 (output ρ v gs cap))
      (A k * (16+cap+s+q+gs.length)^b)

end GI.RAM.First.Scan
