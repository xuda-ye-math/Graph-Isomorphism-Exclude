module

public import GIReduce.LogSquared.Positions.TreePassiveRoundInitialPrice

@[expose] public section

/-!
# A zero-dimensional input before the enumeration round has an empty frame history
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
    (m : History p ℓ t W (j+1))

private theorem empty_log (main : CFSG) {E : Envelope Y} (S : Inputs p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) (hz : v.d = 0) :
    (frameRun main S v h s).log.events = [] := by
  rw [frameRun.eq_1,dite_eq_right (by omega : ¬ 0 < v.d)]
  rfl

theorem frame_empty (v : Instance p Y z) (hz : v.d = 0)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W) (a : ℕ) :
    frameHistory K ht go m v hs U s r h8 a = [] := by
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  exact congrArg (List.flatMap (Event.dims (issuedAt ht go m K a 0)))
    (empty_log K.main inputs v v.start (fun hp => ⟨s hp,⟨r⟩⟩) hz)

theorem history_empty (v : Instance p Y z) (hz : v.d = 0)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    (hj : j+(k+1) = 8) (a : ℕ) :
    history K ht (k+1) j hj v hs U s r h8 a = [] :=
  frame_empty K ht (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
    (history K ht k (j+1) (by omega)) v hz hs U s r h8 a

end Passive

end Mixed
end GI.LogSquared.Positions
end

