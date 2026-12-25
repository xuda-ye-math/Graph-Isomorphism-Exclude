module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTransfer

@[expose] public section

/-!
# Cyclic transport after eight changes with solvable passive data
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

variable (main : CFSG) (build : Engine R C)
    (v : Instance p Y z) (hs : Group.IsSolvable (perm v.q.incl).toPerm.range)
    (U : Bases v) (code : 0 < v.d → R v)
    (ht : 0 < z.t) (hr : z.r ≤ z.t^8)
    (hw : (∑ i, finrank (v.P.L.E i) (v.P.L.V i) * Nat.clog 2 (Nat.card (v.P.L.E i))) ≤ W)

def smallRun : v.Certificate :=
  eight main ht build v hs U code (v.P.initial hr hw) (by omega)

theorem small_result :
    let x := smallRun main build v hs U code ht hr hw
    answers x.result.answer = mixedSet v.q.task.action v.q.C v.q.x v.q.y ∧
    BudgetTest.Short x.result.answer ∧
    (∀ c, x.result.answer = some c → v.q.task.move c.rep x.unit v.q.x = v.q.y) := by
  intro x
  exact ⟨x.result.sound,x.result.short,x.correct⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

