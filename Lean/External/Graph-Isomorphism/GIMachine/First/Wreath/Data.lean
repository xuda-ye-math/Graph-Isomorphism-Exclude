module

public import GIReduce.Table.Block.Expand
public import GIMachine.First.Restrict.Select

@[expose] public section

/-!
# Local data for a matched block

The two permutations give the chosen transporter on the faithful domain
and the matching of the aligned child rows. Each stabilizer generator
has a faithful column and a permutation of the source children.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful

structure Data (s q : ℕ) where
  shift : Perm s
  matching : Perm q
  ambient : List (Perm s)
  stabilizers : Columns s q
  cells : Matrix s q

variable {G : Type} [Group G] {n m d s q : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

def Data.encode (v : Data s q) :=
  Codec.nat.put s ++ (Codec.nat.put q ++
    ((Codec.permutation s).put v.shift ++ ((Codec.permutation q).put v.matching ++
    ((Codec.permutation s).list.put v.ambient ++
    ((Tables.Packet.columnCodec s q).list.put v.stabilizers ++
      (Tables.Packet.matrixCodec s q).put v.cells)))))

def aligned (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G) (z : (p.grid a c u).Assignment) :
    Data s (p.children a).points.length where
  shift := R.action u
  matching := z.σ
  ambient := R.gens.map R.action
  stabilizers := (Layer.stabilizerList R σ a).map
    (fun g => (R.action g.val,(p.children a).action.toPerm g))
  cells := fun i j => ((p.grid a c u).cell i j).map (GeneratorCoset.project R.action)

end GI.RAM.First.Blocks
