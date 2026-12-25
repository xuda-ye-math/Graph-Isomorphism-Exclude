module

public import GIReduce.Bound.Height.Rows.Bounds
public import GIReduce.Bound.Ordinary.Enlarge.Presented

@[expose] public section

/-!
# Direct use of a row display by the independent enlargement

The transported rows act through the actual image of the top map.
The point permutation retains the entire action of the aligned
group. Its restriction to one row is the cut used in the independent
enlargement, with fixed points on all other rows.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Faithful.Rows GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)

noncomputable def topRows : RightAction x.Q (x.Row b) :=
  down x.top x.pick x.pick_top (x.layer b)

theorem topRows_act (r : x.Row b) (g : x.D) :
    (x.topRows b).act r (x.top g) = (x.layer b).action.act r g :=
  down_act _ _ _ _ _ _

noncomputable def projection : GI.Faithful.Linked.Projection x.D x.Q (x.Row b) (Fin (F.markCount b)) where
  top := x.top
  onto := x.onto
  rows := (x.topRows b).toPerm
  points := (x.points b).toPerm
  owner := x.owner b
  moves g i := by
    rw [RightAction.toPerm_apply,RightAction.toPerm_apply,← map_inv,x.topRows_act,x.equivariant]

noncomputable def presented : Presented d j.degree F.degree (x.layer b).count (F.markCount b) x.D x.Q where
  projection := x.projection b
  cover := x.cover
  faithful := x.faithful
  generators := x.roots
  generated := x.roots_eq
  numbered := x.numbered
  bounded := x.points_class b

theorem point_apply (g : x.D) (p : F.Mark b) :
    (x.projection b).points g (F.markNumber b p) = F.markNumber b (F.marked b g.val p) := by
  change (x.points b).toPerm g _ = _
  rw [RightAction.toPerm_apply,x.points_act,Subgroup.coe_inv,inv_inv]

theorem row_apply (g : x.D) (a : F.Active b) :
    (x.projection b).rows (x.top g) (x.rowOf b a) =
      x.rowOf b (F.activeSlots b g.val a) := by
  change (x.topRows b).toPerm (x.top g) _ = _
  rw [RightAction.toPerm_apply,← map_inv,x.topRows_act,← x.row_act,Subgroup.coe_inv,inv_inv]

theorem cut_apply (r : x.Row b) (g : x.S) (p : F.Mark b) (h : x.rowOf b p.1 = r) :
    (x.projection b).cut r g (F.markNumber b p) = F.markNumber b (F.marked b g.val.val p) :=
  ((x.projection b).cut_inside r g ((x.owner_number b p).trans h)).trans
    (x.point_apply b g.val p)

theorem cut_other (r : x.Row b) (g : x.S) (p : F.Mark b) (h : x.rowOf b p.1 ≠ r) :
    (x.projection b).cut r g (F.markNumber b p) = F.markNumber b p :=
  (x.projection b).cut_outside r g (fun he => h ((x.owner_number b p).symm.trans he))

theorem cut_iff (r : x.Row b) (g : x.S) : (x.projection b).cut r g = 1 ↔
    ∀ p : F.Mark b, x.rowOf b p.1 = r → F.marked b g.val.val p = p := by
  constructor
  · intro hg p hp
    apply (F.markNumber b).injective
    rw [← x.cut_apply b r g p hp,hg,Equiv.Perm.one_apply]
  intro h
  apply Equiv.ext
  intro i
  obtain ⟨p,rfl⟩ := (F.markNumber b).surjective i
  by_cases hp : x.rowOf b p.1 = r
  · rw [x.cut_apply b r g p hp,h p hp,Equiv.Perm.one_apply]
  exact x.cut_other b r g p hp

end GI.Faithful.Ordinary.Frame.RowSource
