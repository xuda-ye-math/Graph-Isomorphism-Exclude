module

public import GIMachine.First.Atom.Exposure.View

@[expose] public section

/-!
# Bottom sections of a fixed table image

The upper node is already supplied on its faithful domain.
Restricting the quotient by the bottom node gives an injective
map and preserves the visible generator list exactly.
-/

namespace GI.RAM.First.Atom.Exposure

open GI.Service GI.ChiefStep GI.Tables.Fixed

variable {d k : ℕ} {x : ImageTask d k} (U : Node x)
    (h : (Node.bot x).group < U.group)

def bottom : Data where
  G := U.group
  T := sectionGroup (Node.bot x).group U.group
  nontrivial := (Node.bot x).nontrivial_section U h
  n := x.b
  D := U.faithfulDomain
  order := rfl
  s := fullList U.group U.gens U.generated
  generated := fullList_eq _ _ _
  φ := (QuotientGroup.mk' (Node.bot x).group).subgroupMap U.group
  onto := MonoidHom.subgroupMap_surjective _ _
  kernel := by
    rw [Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']
    exact Subgroup.bot_subgroupOf _
  t := (Node.bot x).lower U h.le
  denominator := (Node.bot x).lower_eq U h.le

theorem bottom_generators :
    (bottom U h).s.map (bottom U h).D.ρ.toPerm = U.gens.map x.P.subtype := by
  change (fullList U.group U.gens U.generated).map
    (RightAction.ofPerm (x.P.subtype.comp U.group.subtype)).toPerm = _
  rw [RightAction.toPerm_ofPerm,fullList]
  exact (List.map_map (l := liftList U.group U.gens U.generated.le)
    (g := x.P.subtype) (f := U.group.subtype)).symm.trans
    (congrArg (List.map x.P.subtype) (liftList_map _ _ _))

abbrev chosen (u : Data) := (u.D.atom u.s u.generated u.φ u.onto u.t u.denominator).val

theorem bottom_result :
    (bottom U h).D.ρ.toPerm (chosen (bottom U h)) =
      ((Node.bot x).findAtom U h).elem.val := by
  change (RightAction.ofPerm (x.P.subtype.comp U.group.subtype)).toPerm
    (chosen (bottom U h)) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

end GI.RAM.First.Atom.Exposure
