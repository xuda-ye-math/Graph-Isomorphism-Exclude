module

public import GIReduce.LogSquared.Positions.TreePassiveSolvableSize

@[expose] public section

/-!
# Polynomial leaf count in the original prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y]
    {E : Envelope Y} {d : ℕ} {α : Type} (q : Cyclic (ZMod p) E.image d α)
    {e n m : ℕ} (f : Basis (Fin e) (ZMod p) q.F)
    (b : Basis (Fin n) q.F q.V) (a : Basis (Fin m) q.F q.C)

variable [Group.IsSolvable E.image]

def leafBound (d : ℕ) := (d^2+1)^30 * (((d^2)^2+1)^30+1)

variable [DecidableEq Y]
def Cyclic.leafWork : ℕ :=
  letI : DecidableEq q.H := q.injective.decidableEq
  (q.linearLeaf b a).leaves (Coordinates.readBasis f)

theorem Cyclic.leafWork_le : q.leafWork f b a ≤ leafBound d := by
  let : DecidableEq q.H := q.injective.decidableEq
  have hd := (q.linearLeaf_size f b a).2.1
  refine ((q.linearLeaf b a).basis_bound f).trans ?_
  unfold leafBound
  gcongr

end Passive

end Mixed
end GI.LogSquared.Positions
end

