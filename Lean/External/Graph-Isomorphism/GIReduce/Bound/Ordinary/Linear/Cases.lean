module

public import GIReduce.Bound.Ordinary.Linear.Target

@[expose] public section

/-!
# Two sufficient conditions for reaching the prescribed top

An affordable kernel suffices, as does a solvable conjugation
image on the kernel. Neither condition restricts the order or
the solvability of the top itself.
-/

namespace GI.Faithful

open GI.Faithful.Layer

namespace Layer.Stairs

variable {d cap : ℕ} {J : TopBase d} {B T : Slice J} (P : Stairs cap T B)

theorem reached_of_solvable (h : SolvableSection B.group T.group) :
    P.last.group = T.group := by
  by_contra he
  obtain ⟨z,_,hz⟩ := P.obstruction he
  apply hz P.last.group P.last.normal le_rfl z.strict
  apply (action_test J).mpr
  exact (Subgroup.commutator_mono le_rfl z.small).trans
    (((action_test J).mp h).trans P.ascending)

theorem width_mono (B U V T : Slice J) (h : B.group ≤ U.group)
    (hu : U.group ≤ V.group) (hv : V.group ≤ T.group) :
    U.width V ≤ B.width T := by
  have hb := h.trans (hu.trans hv)
  rw [U.width_eq V hu,B.width_eq T hb]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B.group))
  rw [B.card_mul T hb]
  have h₁ := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)
  have h₂ := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hv)
  exact (Nat.mul_le_mul_right _ h₁).trans ((U.card_mul V hu).le.trans h₂)

theorem reached_of_small (h : B.width T ≤ cap) : P.last.group = T.group := by
  by_contra he
  obtain ⟨z,hz,_⟩ := P.obstruction he
  exact hz.not_ge ((width_mono B _ _ T P.ascending z.strict.le z.small).trans h)

end Layer.Stairs

namespace Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j) (hd : 5 ≤ d)

theorem reached_of_solvable (h : SolvableSection j.cover.denominator F.kernel) :
    F.Reached hd :=
  (F.route hd).reached_of_solvable h

theorem reached_of_cyclic [IsCyclic F.project.range] : F.Reached hd := by
  apply F.reached_of_solvable
  let _ := ChiefStep.section_normal (B := j.cover.denominator) (U := F.kernel)
  have he : F.project.range = F.kernel.map j.cover.project := by
    rw [project,MonoidHom.range_comp,Subgroup.range_subtype]
  have hu : IsCyclic (F.kernel.map j.cover.project) := he ▸ inferInstance
  have : IsCyclic (ChiefStep.sectionGroup j.cover.denominator F.kernel) := hu
  exact solvableAction_of_cyclic (ChiefStep.sectionGroup j.cover.denominator F.kernel)

theorem width : (Slice.start (j.single hd).J).width (F.goal hd) =
    Nat.card F.project.range := by
  rw [Slice.width_eq _ _ F.full,project,MonoidHom.range_comp,Subgroup.range_subtype]
  rfl

theorem reached_of_small (h : Nat.card F.project.range ≤ allowance (j := j) hd) :
    F.Reached hd :=
  (F.route hd).reached_of_small ((F.width hd).le.trans h)

theorem reached_of_small_product (h : (∏ i, Nat.card (F.Part i)) ≤ allowance (j := j) hd) :
    F.Reached hd :=
  F.reached_of_small hd (F.product_card.le.trans h)

end Ordinary.Frame
end GI.Faithful
