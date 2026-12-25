module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEnumeration

@[expose] public section

/-!
# The dimension of every terminal request stays below the original dimension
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

def History.Bounded (m : History p ℓ t W j) :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    (a : ℕ), ∀ d ∈ m v hs U s r h8 a, d ≤ v.d

theorem issued_size (ih : m.Bounded) (e : Event p Y z) (d : ℕ)
    (hd : d ∈ e.terminalDims (issuedAt ht go m K a q)) : d ≤ e.atNode.d := by
  classical
  cases e with
  | enter => exact False.elim (List.not_mem_nil hd)
  | terminal w _ => exact (List.mem_singleton.mp hd).le
  | residual w f =>
    by_cases h : Visit K ℓ t W j a w f
    · obtain ⟨c,hc,hd'⟩ := List.mem_flatMap.mp hd
      rw [h.issued_eq ht go m] at hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      let L := h.change.step.next i
      have he := ih L.child L.solvable L.bases L.code
        (L.change.advance h.input L.child.P K.main h.gap h.round (L.threshold.trans h.round.1))
        (L.change.finalSize h.input L.child.P K.main h.gap h.round ht) (radiusRate*a) d hd'
      exact he.trans (h.change.step.prune.small _ i hi)
    · simp [Event.terminalDims,issuedAt,dite_eq_right h] at hd

theorem frame_sizes (ih : m.Bounded) : History.Bounded (leafHistory K ht go m) := by
  intro Y _ _ z v hs U s r h8 a d hd
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  let x := frameRun K.main inputs v v.start (fun hp => ⟨s hp,⟨r⟩⟩)
  change d ∈ x.log.events.flatMap (Event.terminalDims (issuedAt ht go m K a 0)) at hd
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hd
  exact (issued_size K ht go m ih e d h).trans (x.visits e he).2.1

end Passive

end Mixed
end GI.LogSquared.Positions
end

