module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPanelEngine

@[expose] public section

/-!
# Finite normalizer lists and panel bases for the mathematical recursion
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Supplement GI.Service Module
variable {G : Type} [Group G] (K : Subgroup G)

def sylowChoices : Chooser K := fun _ _ => Classical.choice inferInstance

variable [Finite G] (pick : Chooser K)

def normalizerLists : Normalizers.Routine K pick := by
  intro s p _
  let H := nested K pick (listGroup s) p
  refine ⟨(Cut.shortSeeds H).entries.map H.subtype, ?_⟩
  rw [listGroup_map, (Cut.shortSeeds H).top, Subgroup.map_top, Subgroup.subtype_range]

theorem normalizer_short (s : List G) (p : ℕ) (hp : p.Prime) :
    2^(normalizerLists K pick s p hp).val.length ≤ Nat.card (nested K pick (listGroup s) p) := by
  unfold normalizerLists
  simp only [List.length_map]
  exact (Cut.shortSeeds _).short

variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits} (v : Instance p Y z)

def panelBases : Bases v := by
  letI : Module.Finite (ZMod p) v.q.F := Module.Finite.of_finite
  exact ⟨finrank (ZMod p) v.q.F,finrank v.q.F v.q.C,finrank v.q.F v.q.V,
    Module.finBasis _ _,Module.finBasis _ _,Module.finBasis _ _⟩

def firstState (h : v.P.inPrime p) (s : ∀ i, Small (z.t^14) (v.P.T i))
    (a : v.Tuned) (ht : z.t = eighth z.r) : PanelState p (z.t^14) v.P where
  prime := h
  axes := s
  window := ⟨a.1,ht.symm ▸ (eighth_bounds a.1).1,ht.symm ▸ (eighth_bounds a.1).2,le_rfl⟩
  radius := 1
  fits := by rw [one_mul,ht]; exact eighth_spec _
  cutoff := a.2

end Passive

end Mixed
end GI.LogSquared.Positions
end

