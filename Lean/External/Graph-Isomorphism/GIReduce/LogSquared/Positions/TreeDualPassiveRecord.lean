module

public import GIReduce.LogSquared.Positions.TreeDualPassiveRadius

@[expose] public section

/-!
# A passive projection remembers the original solvable action and all matrix domains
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

structure PassiveData (P Y : Type) [Group P] (B : I → PassiveFactor p r) where
  base : P →* Equiv.Perm Y
  solvable : Group.IsSolvable base.range
  factor : ∀ i, P →* (B i).G
  joint : ∀ x, base x = 1 → (∀ i, factor i x = 1) → x = 1

variable (D : PassiveData P Y B)

def restrictPassive (f : Q →* P) (hf : Injective f) : PassiveData Q Y B where
  base := D.base.comp f
  solvable := by
    have := D.solvable
    apply Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective (show (D.base.comp f).range ≤ D.base.range from ?_))
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  factor i := (D.factor i).comp f
  joint x hx hy := hf ((D.joint (f x) hx hy).trans (map_one f).symm)

def passiveMap : P →* D.base.range × (∀ i, (B i).G) :=
  D.base.rangeRestrict.prod (MonoidHom.pi D.factor)

theorem passive_injective : Injective (passiveMap D) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨hb,hf⟩ := Prod.ext_iff.mp (MonoidHom.mem_ker.mp hx)
  exact mem_bot.mpr (D.joint x (congrArg Subtype.val hb) (congrFun hf))

include D in
theorem data_small [Finite I] : Small (sectionBits r) P := by
  have := D.solvable
  have hs := Small.prod (Small.of_solvable (G := D.base.range) (b := sectionBits r))
    (Small.pi (T := fun i => (B i).G) (fun i => (B i).small))
  exact fun T _ _ _ h => hs T (h.along_injective _ (passive_injective D))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

