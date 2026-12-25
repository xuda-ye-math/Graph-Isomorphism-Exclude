module

public import GIReduce.Bound.Ordinary.Linked.Local
public import GITheory.Bound.Linked.Bound

@[expose] public section

/-!
# Numbering the old top together with a root action

Block sums on disjoint finite domains retain both coordinates.
The generators are obtained by one forward map from the current
homogeneous list. No preimage in an abstract quotient is chosen.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (i : Fin k) (z : GeneratorCoset (t.S.isotropy i))

abbrev groupAt := listGroup z.generators

def current := Service.fullList (t.groupAt i z) z.generators rfl

theorem current_eq : listGroup (t.current i z) = ⊤ := Service.fullList_eq _ _ _

theorem current_length : (t.current i z).length = z.generators.length := by
  rw [current,Service.fullList,Service.liftList_length]

abbrev tagsAt := t.S.Tags i (t.groupAt i z)

def tagAction : t.tagsAt i z →* Perm (s + n) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((t.numbered.action.prodMap (t.S.focused i).toPerm.range.subtype).comp
        (t.tagsAt i z).subtype))

theorem tagAction_injective : Function.Injective (t.tagAction i z) :=
  finSumFinEquiv.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    ((t.numbered.injective.prodMap (t.S.focused i).toPerm.range.subtype_injective).comp
      (t.tagsAt i z).subtype_injective))

def markedNumber (hp : GammaHat d t.S.points.toPerm.range) :
    Numbered d (s+n) (t.tagsAt i z) where
  action := t.tagAction i z
  injective := t.tagAction_injective i z
  gens := (t.current i z).map (t.S.tags i (t.groupAt i z)).rangeRestrict
  generated := by
    rw [listGroup_map,t.current_eq,Subgroup.map_top_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]
  classBound := by
    let := Finite.of_injective _ t.numbered.injective
    exact t.S.tags_class _ _ t.numbered.classBound hp

theorem marked_length (hp : GammaHat d t.S.points.toPerm.range) :
    (t.markedNumber i z hp).gens.length = z.generators.length := by
  rw [markedNumber,List.length_map,t.current_length]

end GI.Faithful.Linked.Input
