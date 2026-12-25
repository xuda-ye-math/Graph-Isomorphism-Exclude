module

public import GIReduce.LogSquared.Positions.TreePassiveRoundVisit

@[expose] public section

/-!
# Replay precisely the screened plan used by the residual endpoint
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

include h hp r ha he in
theorem readVisit : Visit K ℓ t W j S.radius v g where
  positive := hp
  large := ha
  selected := he
  solvable := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h.2.2)
  round := r
  prime := S.prime
  axes := S.axes
  window := S.window
  fits := S.fits
  cutoff := S.cutoff

abbrev PanelKit.inputs : Inputs p Y z E :=
  roundInputs K.main ht go E (K.engine ℓ)

def Visit.answer {K : PanelKit p} {v : Instance p Y z}
    {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (u : Visit K ℓ t W j a v g) :=
  u.change.step.prune.answer K.main ht go u.input u.gap u.round

theorem replay_gap :
    let u := readVisit K E v h hp S r g ha he
    ((K.inputs (z := z) ht go E).boundary v h hp ⟨S,⟨r⟩⟩).gap ha g he =
      u.input.q.restore (u.answer ht go).result := by
  dsimp only [PanelKit.inputs,roundInputs,Setup.endpoints,switchGap,PanelKit.engine,
    screenEngine,panelEngine,panelPlans,Visit.answer,Visit.change,Visit.input,Visit.bases,Visit.state]

end Passive

end Mixed
end GI.LogSquared.Positions
end

