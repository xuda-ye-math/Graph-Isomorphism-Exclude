module

public import GIReduce.LogSquared.Positions.TreePassiveNull

@[expose] public section

/-!
# A complete finite frame recursion using only local and boundary services
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

/-- The state carries the encoded data available at a node. The interface
asks for the child's input data, never for its solution or its price. -/
structure Supply (p : ℕ) [Fact p.Prime] (Y : Type) [Fintype Y] [DecidableEq Y]
    (z : Limits) (E : Envelope Y) where
  State : Instance p Y z → Type 1
  setup : ∀ v, E.Allows v → 0 < v.d → State v → Setup v
  boundary : ∀ v, E.Allows v → 0 < v.d → State v → Boundary v
  descend : ∀ v h hp s, let D := setup v h hp s
    ∀ j : (D.front v).Job, (D.next v j).d ≤ v.d → (D.next v j).P.rank < v.P.rank →
      0 < (D.next v j).d → State (D.next v j)

variable {E : Envelope Y} (main : CFSG) (S : Supply p Y z E)

def descendTree (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) : Execution v :=
  if hp : 0 < v.d then
    let D := S.setup v h hp (s hp)
    D.combine v main (S.boundary v h hp (s hp)) hp fun j hd hr =>
      descendTree (D.next v j) (D.inside v E h j hd) (S.descend v h hp (s hp) j hd hr)
  else v.nullRun (Nat.eq_zero_of_not_pos hp)
termination_by v.P.rank
decreasing_by exact hr

end Passive

end Mixed
end GI.LogSquared.Positions
end

