module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRun

@[expose] public section

/-!
# Final call counts for the executed eighth-round sweep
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

variable (v : Instance p Y z) (hs : Group.IsSolvable (perm v.q.incl).toPerm.range)
    (U : Bases v) (code : 0 < v.d → R v) (r : InRound t C W 8 v.P)
    (h : v.active ≤ (C * Named.orderRate)^8 * W)

theorem final_round :
    letI : Group.IsSolvable v.envelope.image := hs
    let a := finalRound v hs U code r (fun _ => h)
    let requests := v.lastCalls v.envelope v.start U
    a = (v.lastSweep U).run (v.lastReply v.envelope v.start U) ∧
    requests.length ≤ 2^((C * Named.orderRate)^8 * W) ∧
    (requests.map (v.lastWork v.envelope v.start U)).sum ≤
      2^((C * Named.orderRate)^8 * W) * leafBound v.d := by
  let _ : Group.IsSolvable v.envelope.image := hs
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨rfl,(v.lastCount v.envelope v.start U).trans hl,
    (v.lastTotal v.envelope v.start U).trans (Nat.mul_le_mul_right _ hl)⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

