module

public import GIReduce.LogSquared.Positions.TreeDualPassiveRecord

@[expose] public section

/-!
# Add the new fixed spaces while retaining all earlier ambient groups
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {p r : ℕ} {I J Y P Q : Type} [Group P] [Group Q]
    {B : I → PassiveFactor p r} {C : J → PassiveFactor p r}

def appendPassive (D : PassiveData P Y B) (C : J → PassiveFactor p r)
    (f : Q →* P) (v : ∀ j, Q →* (C j).G)
    (h : ∀ x, f x = 1 → (∀ j, v j x = 1) → x = 1) :
    PassiveData Q Y (Sum.elim B C) where
  base := D.base.comp f
  solvable := by
    have := D.solvable
    apply Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective (show (D.base.comp f).range ≤ D.base.range from ?_))
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  factor
    | .inl i => (D.factor i).comp f
    | .inr j => v j
  joint x hx hy := h x (D.joint _ hx (fun i => hy (.inl i))) (fun j => hy (.inr j))

def startPassive (p r : ℕ) (u : P →* Equiv.Perm Y)
    (hu : Injective u) (hs : Group.IsSolvable u.range) :
    PassiveData P Y (fun i : Empty => (i.elim : PassiveFactor p r)) where
  base := u
  solvable := hs
  factor i := i.elim
  joint _ hx _ := hu (hx.trans (map_one _).symm)

theorem append_width [Fintype I] [Fintype J] :
    (∑ k, passiveWidth (Sum.elim B C k)) =
      (∑ i, passiveWidth (B i)) + ∑ j, passiveWidth (C j) := by
  rw [Fintype.sum_sum_type]
  rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

