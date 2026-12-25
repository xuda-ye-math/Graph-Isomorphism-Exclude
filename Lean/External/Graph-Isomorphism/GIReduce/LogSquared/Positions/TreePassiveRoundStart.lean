module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLocalInputs

@[expose] public section

/-!
# Initialize small-section comparison on a tuned input without child data
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (main : CFSG) (c : CoverFacts) (facts : PolarFacts) (M : Meets) (W : CoordinateWork p)
    (v : Instance p Y z) (h : v.P.inPrime p) (s : ∀ i, Small (z.t^14) (v.P.T i))
    (a : v.Tuned) (ht : z.t = eighth z.r)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range)

def startPanel : v.Certificate :=
  panelSolve main c facts v (firstState v h s a ht) (coordinateWork M W) hs (panelBases v) ht

theorem start_result :
    let x := startPanel main c facts M W v h s a ht hs
    answers x.result.answer = mixedSet v.q.task.action v.q.C v.q.x v.q.y ∧
    BudgetTest.Short x.result.answer ∧
    (∀ r, x.result.answer = some r → v.q.task.move r.rep x.unit v.q.x = v.q.y) :=
  panel_result main c facts v (firstState v h s a ht) (coordinateWork M W) hs (panelBases v) ht

/-- Existence only. A charged realization must use the specific input domains. -/
def finiteMeets : Meets := by
  intro G P _ _ _ D q
  letI := Finite.of_injective _ D.faithful
  exact Classical.choice q.reply_exists

end Passive

end Mixed
end GI.LogSquared.Positions
end

