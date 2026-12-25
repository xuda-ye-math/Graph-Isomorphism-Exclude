module

public import GIReduce.Abelian.Heavy.Select
public import GITheory.Abelian.Heavy.Iterate

@[expose] public section

/-!
# Computing a candidate on the permutation cover

Each update works on the restricted action of the current subgroup on
the original points. Commutator generators, simple kernel intersections
and the resulting node all use at most the square of the degree many
stored generators after compression.
-/

namespace GI.Abelian.Heavy.Compute

open GI.Service GI.Vector.Affine.Search Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (A B U W : Node G (Fintype.card X))

def update (ha : A.group ≤ W.group) : Node G (Fintype.card X) :=
  let R := inside (bracket D B W s hs) W (commutator_le_right _ _)
  let L := inside A W ha
  let E := D.restrict W.group
  { group := strip A.group B.group W.group
    normal := inferInstance
    gens := (select E (full W) (generated W) L R).map W.group.subtype
    generated := by rw [listGroup_map,select_eq]; rfl
    short := by rw [List.length_map]; exact select_length _ _ _ _ _ }

def descend (ha : A.group ≤ U.group) :
    (m : ℕ) → {W : Node G (Fintype.card X) // W.group = iterate A.group B.group U.group m}
  | 0 => ⟨U,rfl⟩
  | i+1 =>
    let r := descend ha i
    let h := (iterate_above A.group B.group U.group ha i).trans r.property.ge
    ⟨update D s hs A B r.val h,congrArg (strip A.group B.group) r.property⟩

def recover (ha : A.group ≤ U.group) : Node G (Fintype.card X) :=
  (descend D s hs A B U ha (Fintype.card X ^ 2)).val

variable (ha : A.group ≤ B.group) (l : Layer B.group U.group)

theorem recover_eq [Finite G] {C : Subgroup G} [C.Normal] (hc : A.group ≤ C)
    (pass : Pass A.group B.group U.group C) :
    (recover D s hs A B U (ha.trans l.strict.le)).group = C :=
  (descend D s hs A B U _ _).property.trans
    (iterate_eq (power_bound D) hc pass.perfect pass.central pass.spans.symm)

theorem recover_above (h : A.group ≤ U.group) :
    A.group ≤ (recover D s hs A B U h).group :=
  (iterate_above A.group B.group U.group h _).trans (descend D s hs A B U h _).property.ge

end GI.Abelian.Heavy.Compute
