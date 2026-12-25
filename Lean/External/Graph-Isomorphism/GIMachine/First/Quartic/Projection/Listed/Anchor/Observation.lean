module

public import GIMachine.First.Quartic.Projection.Listed.Model

@[expose] public section

/-!
# Equality of two anchor images

The observation depends only on the stabilizer of the distinguished
point. We may therefore compute it using the regular action of the
quotient, even when the supplied domain includes auxiliary points.
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches

variable {S H X Y : Type} [Group S] [Group H] {w : S →* Wreath H X}

private theorem agrees (ρ : RightAction S Y) (y : Y) (g h : S) :
    g * h⁻¹ ∈ ρ.stabilizer y ↔ ρ.act y g = ρ.act y h := by
  rw [RightAction.mem_stabilizer,RightAction.act_mul,RightAction.act_eq_iff,inv_inv]
  exact eq_comm

theorem observation (R : Domain w Y) (i : X) (g h : S) :
    R.action.act (R.anchor i) g = R.action.act (R.anchor i) h ↔
      (w g).outer⁻¹ i = (w h).outer⁻¹ i ∧ (w g).base i = (w h).base i := by
  rw [← agrees,← R.exact,regular_idle,agrees,anchor_apply,anchor_apply,Prod.mk.injEq]

variable {d q : ℕ} (J : TopBase d)

def localNumber : Numbered J.degree J.degree J.cover.group where
  action := J.cover.group.subtype
  injective := J.cover.group.subtype_injective
  gens := J.cover.generators
  generated := J.cover.generated
  classBound := GammaHat.of_injective J.cover.group.subtype J.cover.group.subtype_injective
    (GammaHat.perm (by simp))

theorem recorded (R : Domain (Wreath.map (Fin q) J.cover.project) Y)
    (i : Fin q) (g h : Wreath J.cover.group (Fin q)) :
    R.action.act (R.anchor i) g = R.action.act (R.anchor i) h ↔
      (g.outer⁻¹ i).val = (h.outer⁻¹ i).val ∧
      J.cover.group.subtype (g.base i) * (J.cover.group.subtype (h.base i))⁻¹ ∈
        listGroup (J.cover.relations.map J.cover.group.subtype) := by
  rw [observation,Fin.val_inj,← map_inv,← map_mul,listGroup_map,
    Subgroup.mem_map_iff_mem J.cover.group.subtype_injective,J.cover.denominator_generated,
    ← J.cover.project_eq_iff]
  rfl

end GI.RAM.QuarticProjection.Listed.Anchor
