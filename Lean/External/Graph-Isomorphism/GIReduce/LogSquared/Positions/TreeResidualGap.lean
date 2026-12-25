module

public import GIReduce.LogSquared.Positions.TreeSourceList
public import GITheory.Group.Services.Supplement

@[expose] public section

/-!
# Every supplement with nilpotent intersection has the strict movement gap
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (t : ℕ)

def Strict (J : Subgroup G) : Prop :=
  ∀ H : Subgroup J, Group.IsPerfect H → H ≠ ⊥ →
    4*t < (A.onGroup J.subtype).movement H

theorem strict_of_nilpotent (J : Subgroup G)
    (hn : Group.IsNilpotent (A.core t ⊓ J : Subgroup G)) : Strict A t J := by
  intro H hH hne
  by_contra! hm
  have he : A.movement (H.map J.subtype) ≤ 4*t := by
    simp only [Named.movement,Movement.along]
    exact hm
  have hl := A.into_core (Y := H.map J.subtype) ⟨Group.IsPerfect.map _,he⟩
  have hle : H.map J.subtype ≤ A.core t ⊓ J := by
    refine le_inf hl ?_
    rintro _ ⟨u,_,rfl⟩
    exact u.property
  have ho : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hne
  have hs := Group.isSolvable_of_isSolvable_injective (inclusion_injective hle)
  exact Group.IsPerfect.not_isSolvable H
    (Group.isSolvable_of_isSolvable_injective
      (show Function.Injective (H.equivMapOfInjective J.subtype J.subtype_injective).toMonoidHom
        from (H.equivMapOfInjective J.subtype J.subtype_injective).injective))

theorem strict_exists [Finite G] :
    ∃ J : Subgroup G, A.core t ⊔ J = ⊤ ∧ Strict A t J := by
  obtain ⟨J,he,hn⟩ := GI.Supplement.exists_supplement (A.core t)
  exact ⟨J,(sup_comm _ _).trans he,strict_of_nilpotent A t J hn⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

