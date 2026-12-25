module

public import GIReduce.LogSquared.Positions.TreePassiveExact

@[expose] public section

/-!
# Execute with boundary solvers only at enumerated kernels and selected supplements
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

structure Inputs (p : ℕ) [Fact p.Prime] (Y : Type) [Fintype Y] [DecidableEq Y]
    (z : Limits) (E : Envelope Y) where
  State : Instance p Y z → Type 1
  setup : ∀ v, E.Allows v → 0 < v.d → State v → Setup v
  boundary : ∀ v h hp s, Endpoints v (setup v h hp s)
  descend : ∀ v h hp s, let D := setup v h hp s
    ∀ j : (D.front v).Job, (D.next v j).d ≤ v.d → (D.next v j).P.rank < v.P.rank →
      0 < (D.next v j).d → State (D.next v j)

variable {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)

def frameRun (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) : Execution v :=
  if hp : 0 < v.d then
    let D := S.setup v h hp (s hp)
    D.exactRun v (S.boundary v h hp (s hp)) main hp fun j hd hr =>
      frameRun (D.next v j) (D.inside v E h j hd) (S.descend v h hp (s hp) j hd hr)
  else v.nullRun (Nat.eq_zero_of_not_pos hp)
termination_by v.P.rank
decreasing_by exact hr

end Passive

end Mixed
end GI.LogSquared.Positions
end

