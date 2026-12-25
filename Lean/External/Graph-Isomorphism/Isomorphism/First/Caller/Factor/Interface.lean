module

public import Isomorphism.First.Caller.Factor.Abelian

@[expose] public section

/-!
# Numbered lower and upper generator lists for the first factor

The faithful and row actions of each generated element stay paired.
The original input is retained after the two lists. The two leading
sizes allow the consumer to skip either variable-sized list.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.Tables GI.RAM

variable {G : Type} [Group G] {d a s : ℕ}
    (y : Fixed.Task d a s G) (F : Fixed.First y.image) (c : Cells G y.b)

def factorInput := firstData F ++ (packet y.base y.action c).encode

def factorList (l : List G) :=
  (Tables.Packet.columnCodec s y.b).list.put (l.map (y.base.action.prod y.action.toPerm))

def factorOutput :=
  Codec.nat.put s ++ (Codec.nat.put y.b ++
    (factorList y (y.first F).lower ++
    (factorList y (y.first F).upper ++ factorInput y F c)))

structure FactorRoutine where
  program : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {d a s : ℕ} (y : Fixed.Task d a s G)
      (F : Fixed.First y.image) (c : Cells G y.b) (x : State), First.high k x →
    RunsTo (program k) (x.set 0 (factorInput y F c)) (x.set 0 (factorOutput y F c))
      (A*((factorInput y F c).length+2)^b)

end GI.Graph.FirstPlans.Frame.Layers
