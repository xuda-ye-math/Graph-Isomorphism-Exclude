module

public import GIMachine.First.Wreath.Data

@[expose] public section

/-!
# Unmatched input for one aligned block

The packet retains the parent transporter and the exact source
stabilizer list. The target columns are already in the transported
order. The matching routine only has to insert its permutation.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful

structure Raw (s q : ℕ) where
  shift : Perm s
  ambient : List (Perm s)
  stabilizers : Columns s q
  cells : Matrix s q

variable {G : Type} [Group G] {n m d s q : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

def Raw.encode (v : Raw s q) :=
  Codec.nat.put s ++ (Codec.nat.put q ++
    ((Codec.permutation s).put v.shift ++
    ((Codec.permutation s).list.put v.ambient ++
    ((Tables.Packet.columnCodec s q).list.put v.stabilizers ++
      (Tables.Packet.matrixCodec s q).put v.cells))))

def raw (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G) :
    Raw s (p.children a).points.length where
  shift := R.action u
  ambient := R.gens.map R.action
  stabilizers := (Layer.stabilizerList R σ a).map
    (fun g => (R.action g.val,(p.children a).action.toPerm g))
  cells := fun i j => ((p.grid a c u).cell i j).map (GeneratorCoset.project R.action)

end GI.RAM.First.Blocks
