module

public import GIReduce.LogSquared.Positions.TreePassiveRoundResolved

@[expose] public section

/-!
# Faithful passive labels for the new product on the original radical domain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function
variable {I R X : Type} {T : I → Type} [∀ i, Group (T i)] [Group R]
    (E : Domain R X)

def newLabels (T : I → Type) [∀ i, Group (T i)] : (∀ i, T i) × R →* Full T X :=
  (MonoidHom.fst _ _).prod (E.ρ.toPerm.comp (MonoidHom.snd _ _))

theorem newLabels_injective : Injective (newLabels E T) := by
  intro a b h
  apply Prod.ext
  · have e := congrArg Prod.fst h
    exact e
  · have e := congrArg Prod.snd h
    exact E.faithful e

variable {H : Type} [Group H] (f : H →* (∀ i, T i) × R)

theorem newLabels_solvable [Group.IsSolvable R] :
    Group.IsSolvable (perm ((newLabels E T).comp f)).toPerm.range := by
  rw [perm,RightAction.toPerm_ofPerm]
  have h : ((MonoidHom.snd _ _).comp ((newLabels E T).comp f)).range ≤ E.ρ.toPerm.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨(f g).2,rfl⟩
  let _ : Group.IsSolvable E.ρ.toPerm.range :=
    Group.isSolvable_of_surjective E.ρ.toPerm.rangeRestrict_surjective
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)

variable [Fintype I] [∀ i, Fintype (T i)] [Fintype X]

def newDomain (T : I → Type) [∀ i, Group (T i)] [∀ i, Fintype (T i)] :
    Domain ((∀ i, T i) × R) (Points T X) where
  ρ := (onPoints T X).comap (newLabels E T)
  faithful := by
    intro a b h
    apply newLabels_injective E
    apply (onPoints T X).eq_of_act_eq (detects T X)
    intro x
    have he := DFunLike.congr_fun (congrArg Inv.inv h) x
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at he
    exact he
  points := (domain T X).points
  covers := (domain T X).covers
  nodup := (domain T X).nodup

end Passive

end Mixed
end GI.LogSquared.Positions
end

