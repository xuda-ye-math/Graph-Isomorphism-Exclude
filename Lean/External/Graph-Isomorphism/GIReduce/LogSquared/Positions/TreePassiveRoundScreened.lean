module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTight

@[expose] public section

/-!
# Install the local zero test at every product change of the eight-round run
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]

def screenEngine (build : Engine R C) : Engine R C := by
  intro Y _ _ z v h s
  let B := build v h s
  exact ⟨B.1,B.2.1,B.2.2.1,fun large w hw hd hs hg U =>
    (B.2.2.2 large w hw hd hs hg U).prune⟩

variable (main : CFSG) (build : Engine R C) (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (code : 0 < v.d → R v) (hr : 0 < z.r) (ht : z.t = eighth z.r)

def screenedRun : v.Certificate :=
  smallRun main (screenEngine build) v hs U code
    (ht.symm ▸ (eighth_bounds hr).1 : 0 < z.t)
    (by rw [ht]; exact eighth_spec _) (le_refl v.P.widthSum)

theorem screened_result :
    let x := screenedRun main build v hs U code hr ht
    answers x.result.answer = mixedSet v.q.task.action v.q.C v.q.x v.q.y ∧
    BudgetTest.Short x.result.answer ∧
    (∀ c, x.result.answer = some c → v.q.task.move c.rep x.unit v.q.x = v.q.y) := by
  intro x
  exact ⟨x.result.sound,x.result.short,x.correct⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

