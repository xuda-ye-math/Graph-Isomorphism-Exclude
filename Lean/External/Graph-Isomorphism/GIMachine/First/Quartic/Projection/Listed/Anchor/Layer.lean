module

public import GIMachine.First.Quartic.Projection.Listed.Anchor.Observation
public import GIReduce.Bound.Layers.Question

@[expose] public section

/-!
# Identity marks in the action across a quotient layer

The marked point is followed by the right action. Its second coordinate
is the quotient of the second local entry by the first on the left.
The two local entries come from the same destination block.
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches

section

variable {G H S X : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (R : Domain (Layer.target p f) X) (i : Fin q)

theorem layer_point (z : Layer.matched p f) :
    ((Layer.action p f).act (i,1) z).2.val =
      ((p z.val.1).base i)⁻¹ * (p z.val.2).base i := by
  change ((p z.val.1).base i)⁻¹ * 1 * (((p z.val.2).base i)⁻¹)⁻¹ = _
  rw [mul_one,inv_inv]

theorem layer_observation (g h : Layer.matched p f) :
    R.action.act (R.anchor (i,1)) g = R.action.act (R.anchor (i,1)) h ↔
      (p g.val.1).outer⁻¹ i = (p h.val.1).outer⁻¹ i ∧
      ((p g.val.1).base i)⁻¹ * (p g.val.2).base i =
        ((p h.val.1).base i)⁻¹ * (p h.val.2).base i := by
  rw [observation]
  change (((Layer.action p f).toPerm g)⁻¹ (i,1) =
    ((Layer.action p f).toPerm h)⁻¹ (i,1) ∧ () = ()) ↔ _
  rw [and_iff_left rfl, RightAction.inv_toPerm_apply, RightAction.inv_toPerm_apply,
    Prod.ext_iff, Subtype.ext_iff, layer_point, layer_point]
  rfl

end

variable {d : ℕ} (t : TopQuestion d) (B U : Layer.Slice t.J)
    (hu : B.group ≤ U.group)

abbrev accepted := Layer.matched (t.quotient B) (B.passage U hu)

abbrev marks := Layer.domain (t.quotient B) (B.passage U hu)
  t.faithful t.faithful_injective (B.listing U hu)

def difference (i : Fin t.q) (z : t.Source × t.Source) :=
  (z.1.base i)⁻¹ * z.2.base i

theorem slice_observation (i : Fin t.q) (g h : accepted t B U hu) :
    (marks t B U hu).action.act ((marks t B U hu).anchor (i,1)) g =
      (marks t B U hu).action.act ((marks t B U hu).anchor (i,1)) h ↔
      (g.val.1.outer⁻¹ i).val = (h.val.1.outer⁻¹ i).val ∧
      t.J.cover.group.subtype (difference t i g.val) *
        (t.J.cover.group.subtype (difference t i h.val))⁻¹ ∈
        listGroup (B.gens.map t.J.cover.group.subtype) := by
  rw [layer_observation,Fin.val_inj,← map_inv,← map_mul,listGroup_map,
    Subgroup.mem_map_iff_mem t.J.cover.group.subtype_injective,B.generated]
  apply and_congr_right'
  have eq := B.cover.project_eq_iff (difference t i g.val) (difference t i h.val)
  rw [difference,difference,map_mul,map_mul,map_inv,map_inv] at eq
  exact eq

end GI.RAM.QuarticProjection.Listed.Anchor
