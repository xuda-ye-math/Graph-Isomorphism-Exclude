module

public import GIReduce.LogSquared.Positions.TreePassiveRoundNewLabels

@[expose] public section

/-!
# The common cover acts faithfully on the two numbered domains
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function
variable {B G Q X Y : Type} [Group B] [Group G] [Group Q] (π : B →* Q) (η : G →* Q)

variable (D : Domain B X) (E : Domain G Y)

def bridgeAction :=
  (D.ρ.comap (back π η)).sum (E.ρ.comap (forward π η))

theorem bridgeFaithful : Injective (bridgeAction π η D E).toPerm := by
  intro a b h
  have eq (x : X ⊕ Y) :
      (bridgeAction π η D E).act x a = (bridgeAction π η D E).act x b := by
    rw [← RightAction.inv_toPerm_apply,← RightAction.inv_toPerm_apply,h]
  apply Subtype.ext
  exact Prod.ext (D.ρ.eq_of_act_eq D.faithful fun x => Sum.inl.inj (eq (.inl x)))
    (E.ρ.eq_of_act_eq E.faithful fun y => Sum.inr.inj (eq (.inr y)))

def bridgeDomain : Domain (bridge π η) (X ⊕ Y) where
  ρ := bridgeAction π η D E
  faithful := bridgeFaithful π η D E
  points := D.points.map Sum.inl ++ E.points.map Sum.inr
  covers := by
    intro x
    cases x with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (D.covers x))
    | inr y => exact List.mem_append_right _ (List.mem_map_of_mem (E.covers y))
  nodup := by
    apply List.Nodup.append (D.nodup.map Sum.inl_injective) (E.nodup.map Sum.inr_injective)
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    simp at hy

theorem bridge_degree {I : Type} [Fintype I] [Fintype X] {T : I → Type}
    [∀ i, Fintype (T i)] : Fintype.card (X ⊕ Points T X) =
      2 * Fintype.card X + ∑ i, Fintype.card (T i) := by
  rw [Fintype.card_sum,points_count]
  omega

end Passive

end Mixed
end GI.LogSquared.Positions
end

