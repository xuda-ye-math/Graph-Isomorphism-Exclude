module

public import GIReduce.Bound.LogSquared.Marks.Bound
public import GIReduce.Bound.Height.Align.Goal

@[expose] public section

/-!
# Recovering the identical pair target with shorter rows

Only the points have changed. The top, the two lifted generator
lists and the right shift are still taken in the original group.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
open Function
variable {F} (x : F.RowSource)

open GI.Faithful.Linked
def projection : GI.Faithful.Linked.Projection x.D x.Q (x.Row b) (Fin (count F b)) where
  top := x.top
  onto := x.onto
  rows := (x.topRows b).toPerm
  points := (points b x).toPerm
  owner := owner b x
  moves g i := by
    rw [RightAction.toPerm_apply,RightAction.toPerm_apply,← map_inv,x.topRows_act,equivariant b x]

def presented : Presented d j.degree F.degree (x.layer b).count (count F b) x.D x.Q where
  projection := projection b x
  cover := x.cover
  faithful := x.faithful
  generators := x.roots
  generated := x.roots_eq
  numbered := x.numbered
  bounded := points_class b x

theorem point_apply (g : x.D) (p : Point F b) :
    (projection b x).points g (index F b p) = index F b (restrict F b g.val p) := by
  change (points b x).toPerm g _ = _
  rw [RightAction.toPerm_apply,points_act b x,Subgroup.coe_inv,inv_inv]


def side (A : (x.presented b).Side) : (presented b x).Side where
  group := A.group
  generators := A.generators
  generated := A.generated
  onto := A.onto

theorem same_points (g h : x.D) :
    (projection b x).points g = (projection b x).points h ↔
      (x.projection b).points g = (x.projection b).points h := by
  rw [← mul_inv_eq_one,← mul_inv_eq_one (a := (x.projection b).points g),← map_inv,
    ← map_mul,← map_inv,← map_mul,← MonoidHom.mem_ker,← MonoidHom.mem_ker]
  exact SetLike.ext_iff.mp (same_kernel b x) _

theorem target (A B : (x.presented b).Side) (t : x.D) :
    (side b x A).target (side b x B) ((projection b x).points t) =
      A.target B ((x.projection b).points t) := by
  ext z
  have he := same_points b x z.1 (z.2*t)
  rw [map_mul,map_mul] at he
  exact and_congr_right' (and_congr_right' (and_congr_right' he))

theorem goal (s : F.Stage b) (z : GeneratorCoset (j.cover.group × j.cover.group)) :
    (side b (s.source z) (s.left z)).target (side b (s.source z) (s.right z))
      ((projection b (s.source z)).points (s.offset z).val) = s.goal z :=
  target b (s.source z) (s.left z) (s.right z) (s.offset z).val

end GI.LogSquared.Marks
end
