module

public import GITheory.Group.Height.Bands.Piece

@[expose] public section

/-!
# The two-stage schedule in an arbitrary finite group

The first nonabelian part is complemented in the terminal residual
by the second part together with the abelian center. The same
description works for a trivial group, with all parts trivial.
-/

namespace GI.Height

open Subgroup

variable (G : Type) [Group G] [Finite G]

theorem parts : part G (some false) ⊔ part G (some true) ⊔ part G none = terminal G := by
  rw [part,part,part,← Subgroup.map_sup,← Subgroup.map_sup,piece,piece,piece,
    (terminal_layer G).exhaust,Subgroup.map_top,subtype_range]

theorem parts_center :
    (part G (some false) ⊔ part G (some true)) ⊓ part G none = ⊥ := by
  rw [part,part,part,← Subgroup.map_sup,← Subgroup.map_inf _ _ _ (terminal G).subtype_injective,
    piece,piece,piece,(terminal_layer G).split,(terminal_layer G).derived_center,Subgroup.map_bot]

theorem parts_disjoint : part G (some false) ⊓ part G (some true) = ⊥ := by
  rw [part,part,← Subgroup.map_inf _ _ _ (terminal G).subtype_injective,
    piece,piece,(terminal_layer G).disjoint,Subgroup.map_bot]

theorem parts_split :
    part G (some false) ⊓ (part G (some true) ⊔ part G none) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_sup_of_normal_right.mp hx.2
  let hm := (part G (some false) ⊔ part G (some true) : Subgroup G)
  have he : z ∈ part G (some false) ⊔ part G (some true) :=
    (mul_mem_cancel_left (show b ∈ hm from (show part G (some true) ≤ hm from le_sup_right) hb)).mp ((show part G (some false) ≤ hm from le_sup_left) hx.1)
  have hv := mem_bot.mp ((parts_center G).le ⟨he,hz⟩)
  have ha := hx.1
  rw [hv,mul_one] at ha ⊢
  exact (parts_disjoint G).le ⟨ha,hb⟩

theorem parts_commute :
    ⁅part G (some false),part G (some true) ⊔ part G none⁆ = ⊥ :=
  bot_unique ((commutator_le_inf _ _).trans (parts_split G).le)

instance part_perfect (b : Bool) : Group.IsPerfect (part G (some b)) := by
  have : Group.IsPerfect (piece (terminal G) (some b)) := (terminal_layer G).band_perfect b
  exact Group.IsPerfect.ofSurjective
    ((terminal G).subtype.subgroupMap_surjective (piece (terminal G) (some b)))

instance part_abelian : IsMulCommutative (part G none) :=
  ((terminal G).subtype.subgroupMap_surjective (center (terminal G))).isMulCommutative

end GI.Height

