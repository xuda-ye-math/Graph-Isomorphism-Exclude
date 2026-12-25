module

public import GIReduce.Bound.LogSquared.Wide.SplitShort
public import GIReduce.Bound.Height.AlignedTables.Numbered

@[expose] public section

/-!
# Adjoining the label group to the local projection

Only the new list needs sifting. The old top acts exactly as before.
The product group is retained during recovery, so the two actions
may be correlated on the original coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

variable (Z : LocalBase d)

def numbered : Numbered d Z.degree Z.group where
  action := Z.group.subtype
  injective := Z.group.subtype_injective
  gens := Z.gens
  generated := Z.generated
  classBound := Z.classBound

def short : LocalBase d := { Z with
  gens := (numbered Z).reduced.gens
  generated := (numbered Z).reduced.generated }

abbrev enlarged (R : Numbered d s G) (Z : LocalBase d) :
    Numbered d (s+Z.degree) (G × Z.group) :=
  addAuxiliary R (short Z)

theorem length (R : Numbered d s G) :
    (enlarged R Z).gens.length ≤ R.gens.length + Z.degree^2 := by
  change (productGenerators R.gens (numbered Z).reduced.gens).length ≤ _
  simp only [productGenerators,List.length_append,List.length_map]
  exact Nat.add_le_add_left (numbered Z).reduced_bound _

def extend : Split (enlarged R Z) where
  b := S.b
  t := S.t + Z.degree
  top := S.top.comp (MonoidHom.fst _ _)
  localAction := (addAuxiliary S.tail Z).action.comp
    (S.localAction.rangeRestrict.prodMap (MonoidHom.id _))
  joint := by
    intro x y h
    apply S.injective Z
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  top_le := S.top_le.trans (Nat.le_add_right _ _)
  local_le := Nat.add_le_add_right S.local_le _

theorem top : (extend S Z).top.range = S.top.range := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨(x,1),rfl⟩

end GI.LogSquared.Wide.Labels
end
