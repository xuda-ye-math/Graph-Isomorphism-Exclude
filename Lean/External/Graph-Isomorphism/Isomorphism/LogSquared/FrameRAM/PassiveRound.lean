module

public import Isomorphism.LogSquared.FrameRAM.PassiveScale

@[expose] public section

/-! # Retain the passive round number, section bound and score after every internal call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {s w : Profile} {t W j : ℕ} {v : Node}

structure Round (t W j : ℕ) (s : Profile) : Prop where
  solvable : Group.IsSolvable s.passive
  state : Nonempty (PanelState s.p (t^14) s.P)
  score : InRound t (pairRate 1) W j s.P

theorem Round.thin (h : Round t W j s) (d : s.Restricts w) : Round t W j w := by
  obtain ⟨J,hJ,rfl⟩ := d
  have _ := h.solvable
  exact ⟨Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hJ),h.state,h.score⟩

theorem Round.erase (h : Round t W j s) (d : s.Deletes w) : Round t W j w := by
  obtain ⟨B,J,hJ,rfl⟩ := d
  have _ := h.solvable
  exact ⟨Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hJ),
    ⟨afterDelete h.state.some B⟩,h.score.drop B⟩

theorem Round.absolute (a : Round t W j v.profile) (g : v.StrictInput) :
    Gap (named v.v.P.L v.v.q.incl) ⊤ v.z.t := by
  let _ : Group.IsSolvable v.v.envelope.image := a.solvable
  exact v.v.silent_gap v.v.envelope v.v.start g

open DualAxis

theorem PassiveView.Chart.start {r : ℕ} {b : PassiveView v r W} (m : b.Chart) :
    Round (Passive.eighth (terminalRadius r W)) b.family.widthSum 0 m.node.profile :=
  ⟨m.solvable,⟨firstState m.node.v b.family.prime b.family.small (b.family.tuned b.job) rfl⟩,
    initial_round m.node.v rfl⟩

end Node

end GI.LogSquared.FrameRAM
end
