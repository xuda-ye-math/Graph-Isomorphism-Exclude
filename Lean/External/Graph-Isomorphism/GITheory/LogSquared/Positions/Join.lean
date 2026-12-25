module

public import GITheory.LogSquared.Positions.Witness
public import GITheory.LogSquared.Positions.Terminal

@[expose] public section

/-!
# Generating the perfect small-movement join by terminal groups of frame tests
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

def eligible (r : ℕ) (Y : Subgroup G) : Prop :=
  Group.IsPerfect Y ∧ A.movement Y ≤ 4*r

def core (r : ℕ) : Subgroup G := ⨆ Y, ⨆ (_ : A.eligible r Y), Y

theorem into_core {r : ℕ} {Y : Subgroup G} (h : A.eligible r Y) : Y ≤ A.core r :=
  le_iSup_of_le Y (le_iSup_of_le h le_rfl)

def generated (m : ℕ) (l : List A.Frame) : Subgroup G :=
  ⨆ x ∈ l, Terminal.last (A.test x) m

theorem frame_join [Finite G] (r m : ℕ) (hm : Nat.card G ≤ 2^m)
    (l : List A.Frame) (hl : ∀ x, x ∈ l ↔ A.length x ≤ 4*r) :
    A.generated m l = A.core r := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => A.into_core ⟨?_,?_⟩
    · exact Terminal.perfect _ m ((Nat.card_le_card_of_injective (A.test x).subtype
        (A.test x).subtype_injective).trans hm)
    exact (A.movement_le (Terminal.last_le (A.test x) m)).trans ((hl x).mp hx)
  refine iSup_le fun Y => iSup_le fun h => ?_
  obtain ⟨x,hx,hs⟩ := (A.frame_iff Y _).mp h.2
  have _ := h.1
  exact le_iSup_of_le x (le_iSup_of_le ((hl x).mpr hx) (Terminal.contains _ m Y hs))

end Named

end GI.LogSquared.Positions
end

