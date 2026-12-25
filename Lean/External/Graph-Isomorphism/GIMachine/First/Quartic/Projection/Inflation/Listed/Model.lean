module

public import GIMachine.First.Quartic.Projection.Inflation.Listed.Domain
public import GIMachine.First.Quartic.Projection.Wide.Model
public import GIMachine.First.Quartic.Projection.Listed.Safe
public import GIReduce.Bound.Quartic.Inflation.Transport.Action

@[expose] public section

/-!
# A listed comparison on the original number of slots

The two faithful copies number the matched subgroup. The outer
permutation of its first component is visible at the beginning of
the first copy. The larger marked domain is needed only for an
individual comparison at a slot.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open GI.Faithful GI.Position Formula First Listed.Anchor

variable {d : ℕ} (t : TopQuestion d) (B U : Layer.Slice t.J) (hu : B.group ≤ U.group)

def model : Listed.Model where
  S := accepted t B U hu
  H := Unit
  Y := Layer.Pair t.points ⊕ (Fin t.q × Unit)
  source := inferInstance
  base := inferInstance
  eqS := Wide.subgroup_eq (G := t.Source × t.Source) (accepted t B U hu)
  eqY := inferInstance
  finite := inferInstance
  q := t.q
  n := t.points+t.points
  w := Layer.Marked.outerAction (t.quotient B) (B.passage U hu)
  u := (Wreath.square t.faithful).comp (accepted t B U hu).subtype
  inj := (Wreath.square_injective _ t.faithful_injective).comp (accepted t B U hu).subtype_injective
  R := Positions.combined _ (RightAction.ofPerm
    (Layer.paired (t.quotient B) (B.passage U hu) t.faithful))
    (by rw [RightAction.toPerm_ofPerm]; exact Layer.paired_injective _ _ _ t.faithful_injective)
    (Layer.pairs t.points) Layer.pairs_full (List.finRange t.q) List.mem_finRange [()] (by simp)

def leaf : (model t B U hu).Leaf :=
  letI := finite t B U hu
  letI := equality t B U hu
  let R := marks t B U hu
  fun i => Equalizer.single R.action (R.anchor (i,1))

theorem outer : Listed.Spread.Outer (model t B U hu) := by
  have h := Listed.Spread.outer_model t
  refine ⟨h.le.trans (Nat.le_add_right _ _),?_⟩
  intro g i
  let j : Fin t.points := Fin.castLE h.le i
  change (Lift.block t.points t.points
    (t.faithful g.val.1,t.faithful g.val.2) (Fin.castAdd t.points j)).val = _
  exact (congrArg Fin.val (Lift.left (t.faithful g.val.1,t.faithful g.val.2) j)).trans
    (h.apply g.val.1 i)

end GI.RAM.QuarticProjection.Inflation.Marked
