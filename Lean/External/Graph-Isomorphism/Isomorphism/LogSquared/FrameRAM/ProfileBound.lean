module

public import Isomorphism.LogSquared.FrameRAM.Profile
public import GIReduce.LogSquared.Positions.TreeDualPanelState

@[expose] public section

/-! # The same passive factors and inherited actions pay for a restricted panel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis
namespace Profile

variable {r W u : ℕ} {s w : Profile}


structure Record (s : Profile) (r W u : ℕ) where
  Z : Type
  [base : Fintype Z]
  O : Type
  [slots : Fintype O]
  B : O → PassiveFactor s.p r
  atlas : DualAxis.Atlas s.P s.p r
  action : PassiveData s.passive Z B
  width : (∑ i, passiveWidth (B i)) + atlas.sum ≤ W
  score : s.P.score ≤ u

attribute [instance] Record.base Record.slots

variable (a : Record s r W u) {J : Subgroup (Equiv.Perm s.Y)}

def Record.thin (h : J ≤ s.passive) : Record (s.thin J) r W u where
  Z := a.Z
  O := a.O
  B := a.B
  atlas := a.atlas
  action := restrictPassive a.action _ (Subgroup.inclusion_injective h)
  width := a.width
  score := a.score

def Record.erase (B : Finset s.P.I) (h : J ≤ s.passive) :
    Record (s.erase B J) r W u where
  Z := a.Z
  O := a.O
  B := a.B
  atlas := a.atlas.drop B
  action := restrictPassive a.action _ (Subgroup.inclusion_injective h)
  width := (Nat.add_le_add_left (a.atlas.drop_sum B) _).trans a.width
  score := (s.P.score_le B).trans a.score

theorem Restricts.record (h : s.Restricts w) (d : Nonempty (Record s r W u)) :
    Nonempty (Record w r W u) := by
  obtain ⟨K,hK,rfl⟩ := h
  exact ⟨d.some.thin hK⟩

theorem Deletes.record (h : s.Deletes w) (d : Nonempty (Record s r W u)) :
    Nonempty (Record w r W u) := by
  obtain ⟨B,J,hJ,rfl⟩ := h
  exact ⟨d.some.erase B hJ⟩

end Profile
end Node

end GI.LogSquared.FrameRAM
end
