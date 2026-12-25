module

public import GIReduce.LogSquared.Coordinates.Genuine

@[expose] public section

/-!
# Returning a genuine stabilizer answer to the numbered matching table
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
namespace MatchTable
open GI.Vector.Affine.Frame
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)
    (i : Fin (Fintype.card A.I)) {b : ℕ}

def numbered (res : Dispatch.Result (Genuine.solutions (A.fixed (A.numbering i))
    (read A i x.source) (read A i x.target)) 0 b) :
    Dispatch.Result (fixed A x i) 0 b := by
  refine (Genuine.reindex _ _ _ (A.stabilizer A.numbering i) res).replace ?_
  ext g
  change (A.fixed (A.numbering i)).act (A.stabilizer A.numbering i g)
      (read A i x.source) = read A i x.target ↔
    (A.numbered.fixed i).act g (read A i x.source) = read A i x.target
  rw [← A.fixed_reindex A.numbering]

end MatchTable
end

end GI.LogSquared.Coordinates

