module

public import GIReduce.Bound.Ordinary.Elementary.Effective
public import GITheory.Abelian.Types.LocalPoints

@[expose] public section

/-!
# The first-coordinate points for active types

Retain the original point and slot actions, composed with the
actual leaf projection. Fixing all the points of one supporting
slot kills the action on the entire isotypic component.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)

def pointAction : RightAction q.leaf.frame.G (Fin j.degree) :=
  RightAction.ofPerm (j.cover.group.subtype.comp q.first)

theorem owner_move (x : Fin j.degree) (g : q.leaf.frame.G) :
    F.owner (q.pointAction.act x g) = (q.slots F).act (F.owner x) g := by
  have he := F.equivariant (q.first g)⁻¹ x
  rw [map_inv] at he
  exact he

private theorem coordinate_one (U : Slice j.base) (hb : j.cover.denominator ≤ U.group)
    (i : Fin F.m) (g : F.kernel) (he : F.factor i g = 1) :
    Slots.coordinate F U hb i g = 1 := by
  apply Subtype.ext
  change Ordinary.Frame.lower U hb (F.factor i g) = 1
  rw [he,map_one]

theorem fixes_piece (i : Fin F.m) (g : q.Γ F)
    (h : ∀ x, F.owner x = i → q.pointAction.act x g.val = x) :
    ∀ y ∈ q.Piece F i, q.leaf.source.ambient.act g.val y = y := by
  apply q.read_silent F i g
  have he : F.factor i (q.asKernel F g) = 1 := by
    apply F.pointwise
    intro x hx
    have hfix : (q.first g.val).val⁻¹ x = x := h x hx
    exact (congrArg (q.first g.val).val hfix).symm.trans
      ((q.first g.val).val.apply_symm_apply x)
  exact coordinate_one F U (q.entry.above.trans v.strict.le) i (q.asKernel F g) he

variable (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

def localPoints : (q.effective F ha).LocalPoints (Fin j.degree) where
  points := q.pointAction
  owner := F.owner
  moves := q.owner_move F
  pointwise i g h y hy := q.fixes_piece F i g h y
    (Slots.moved_le (v := v) F B U q.entry.above hu i hy)

include hu in
theorem fixes_type (a : q.Label F) (g : q.Γ F) (i : Fin F.m)
    (hi : i ∈ q.supporters F ha a)
    (h : ∀ x, F.owner x = i → q.pointAction.act x g.val = x) :
    ∀ y ∈ part a, q.leaf.frame.action.act g.val y = y :=
  (q.localPoints F hu ha).part_fixed (semisimple_normal q.leaf.simple _) a g
    ⟨i,(q.chosen F ha a i).mp hi⟩ h

end GI.Faithful.Ordinary.Elementary.Task
