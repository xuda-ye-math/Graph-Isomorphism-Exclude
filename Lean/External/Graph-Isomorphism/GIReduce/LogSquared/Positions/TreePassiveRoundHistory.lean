module

public import GIReduce.LogSquared.Positions.TreePassiveRoundReplay
public import GIReduce.LogSquared.Positions.TreePassiveRoundSupport
public import GIReduce.LogSquared.Positions.TreePassiveRoundAllowance

@[expose] public section

/-!
# Use the same screened request list and reply function as the endpoint
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

/-- Each history receives exactly the solver's inputs and the radius multiplier.
The latter is redundant on every positive-dimensional invocation. -/
abbrev History (p ℓ t W j : ℕ) [Fact p.Prime] :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (w : Instance p Y z),
    Group.IsSolvable (perm w.q.incl).toPerm.range → Bases w →
    (0 < w.d → PanelState p ℓ w.P) → InRound t (pairRate 1) W j w.P →
    (j = 8 → w.active ≤ (pairRate 1 * Named.orderRate)^8 * W) → ℕ → List ℕ

variable {K : PanelKit p} {v : Instance p Y z}
    {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (ht : 0 < t) (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (m : History p ℓ t W (j+1)) (u : Visit K ℓ t W j a v g)

def Visit.responses : ∀ i, u.change.step.value i :=
  u.change.step.prune.call K.main ht go u.input u.gap u.round

theorem Visit.answer_eq :
    u.answer ht go = u.change.step.prune.plan.run (u.responses ht go) := rfl

def Visit.childCensus (q : ℕ) (i : u.change.step.Job) : Census :=
  let L := u.change.step.next i
  let w := L.child
  let h := L.change.advance u.input w.P K.main u.gap u.round (L.threshold.trans u.round.1)
  let h' := L.change.finalSize u.input w.P K.main u.gap u.round ht
  ⟨q/2,w.weight 0,m w L.solvable L.bases L.code h h' (radiusRate*a)⟩

def Visit.issued (q : ℕ) : List Census :=
  (u.change.step.prune.plan.requests (u.responses ht go)).map (u.childCensus ht m q)

def issuedAt (K : PanelKit p) (a q : ℕ) : Changes p Y z := by
  classical
  intro w f
  exact if h : Visit K ℓ t W j a w f then h.issued ht go m q else []

theorem Visit.issued_eq :
    issuedAt ht go m K a q v g = u.issued ht go m q := by
  unfold issuedAt
  exact dite_eq_left u

theorem event_dims_eq (K : PanelKit p) (a q : ℕ) (e : Event p Y z) :
    e.dims (issuedAt ht go m K a 0) = e.dims (issuedAt ht go m K a q) := by
  classical
  cases e with
  | enter | terminal => rfl
  | residual w f =>
    by_cases h : Visit K ℓ t W j a w f
    · simp only [Event.dims, h.issued_eq ht go m, Visit.issued, List.flatMap_map]
      rfl
    · simp only [Event.dims,issuedAt,dite_eq_right h]

end Passive

end Mixed
end GI.LogSquared.Positions
end

