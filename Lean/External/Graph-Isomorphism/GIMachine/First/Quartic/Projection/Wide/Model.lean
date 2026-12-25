module

public import GIMachine.First.Quartic.Projection.Listed.Spread.Visible
public import GIReduce.Bound.Cyclic.Refine

@[expose] public section

/-!
# Numbering an affine comparison

The source is the subgroup of pairs already agreeing modulo the
cyclic subgroup. A single copy of this source uses two ordinary
permutation domains. Its slot permutation is the one in the first
component of that pair.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First

variable {d : ℕ} (t : TopQuestion d) (j : ℕ) (hj : 0 < j)

def action := (Wreath.square t.faithful).comp t.matching.subtype

abbrev subgroup_eq {G : Type} [Group G] [DecidableEq G] (A : Subgroup G) : DecidableEq A :=
  inferInstance

def model : Listed.Model :=
  letI := t.J.eqVisible j
  letI := t.J.visibleEnum j hj
  { S := t.matching
    H := Equiv.Perm (t.J.visible j)
    Y := t.AffineSpace j
    source := inferInstance
    base := inferInstance
    eqS := subgroup_eq (G := t.Source × t.Source) t.matching
    eqY := inferInstance
    finite := inferInstance
    q := t.q
    n := t.points+t.points
    w := t.affineTarget j
    u := action t
    inj := (Wreath.square_injective _ t.faithful_injective).comp t.matching.subtype_injective
    R := t.affineDomain j hj }

theorem outer : Listed.Spread.Outer (model t j hj) := by
  have h := Listed.Spread.outer_model t
  refine ⟨h.le.trans (Nat.le_add_right _ _),?_⟩
  intro g i
  let x : Fin t.points := Fin.castLE h.le i
  change (Lift.block t.points t.points
    (t.faithful g.val.1,t.faithful g.val.2) (Fin.castAdd t.points x)).val = _
  exact (congrArg Fin.val (Lift.left (t.faithful g.val.1,t.faithful g.val.2) x)).trans
    (h.apply g.val.1 i)

theorem card :
    Fintype.card (model t j hj).Y =
      (t.points+t.points) + t.q * (Nat.card (t.J.visible j) * Nat.card (t.J.visible j)) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (t.PairPoints ⊕ t.FiberPoints j) = _
  rw [TopQuestion.PairPoints,TopQuestion.FiberPoints,Nat.card_sum,Nat.card_sum,
    Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin]

end GI.RAM.QuarticProjection.Wide
