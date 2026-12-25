module

public import GIReduce.LogSquared.Positions.TreePassiveRoundOriginRun

@[expose] public section

/-!
# The boundary answer and child census use the same adaptive query
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (ht : 0 < t)
    (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (E : Envelope Y) [Group.IsSolvable E.image]
    (v : Instance p Y z) (h : E.Allows v) (hp : 0 < v.d)
    (S : PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t)
    (ha : z.M < v.active) (he : g.sub.group = (K.work v hp).1.selected v g.c)

theorem replay_joint (m : History p ℓ t W (j+1)) (q : ℕ) :
    let u := readVisit K E v h hp S r g ha he
    let plan := u.change.step.prune.plan
    let f := u.responses ht go
    ((K.inputs (z := z) ht go E).boundary v h hp ⟨S,⟨r⟩⟩).gap ha g he =
      u.input.q.restore (plan.run f).result ∧
    issuedAt ht go m K S.radius q v g =
      (plan.requests f).map (u.childCensus ht m q) := by
  intro u plan f
  refine ⟨(replay_gap K ht go E v h hp S r g ha he).trans ?_,u.issued_eq ht go m⟩
  exact congrArg (fun c : u.input.Certificate => u.input.q.restore c.result) (u.answer_eq ht go)

theorem Visit.report_pair {v : Instance p Y z}
    {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (u : Visit K ℓ t W j a v g) (hj : j+1+k = 8) (i : u.change.step.Job) :
    let L := u.change.step.next i
    let x := observed K ht L.child L.solvable L.bases L.code
      (L.change.advance u.input L.child.P K.main u.gap u.round (L.threshold.trans u.round.1))
      (L.change.finalSize u.input L.child.P K.main u.gap u.round ht) hj (radiusRate*a)
    u.responses ht (rounds K.main ht (K.engine ℓ) k (j+1) hj) i =
      L.child.q.restore x.1.result ∧
    (u.childCensus ht (history K ht k (j+1) hj) q i).dimensions = x.2 :=
  ⟨rfl,rfl⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

