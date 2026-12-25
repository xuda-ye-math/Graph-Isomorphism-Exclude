module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEngine

@[expose] public section

/-!
# A changed comparison returns through the child's original recovery map
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y]

variable (main : CFSG) (ht : 0 < t) (go : RoundSolver R C t W (j+1))
    (v : Instance p Y z) (h : Gap (named v.P.L v.q.incl) ⊤ z.t)
    (r : InRound t C W j v.P) (s : Switch R v C)

def Switch.call (i : s.Job) : (s.next i).child.Output :=
  let L := s.next i
  let u := L.child
  let B := L.change
  let a := go u L.solvable L.bases L.code
    (B.advance v u.P main h r (L.threshold.trans r.1))
    (B.finalSize v u.P main h r ht)
  u.q.restore a.result

def Switch.answer : v.Certificate :=
  s.plan.run (s.call main ht go v h r)

end Passive

end Mixed
end GI.LogSquared.Positions
end

