module

public import GIReduce.LogSquared.Coordinates.OrbitDigits
public import GIReduce.LogSquared.Coordinates.WholeTest

@[expose] public section

/-! # Recognize a retained transition by its original representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

namespace Physical

def permitted (a : C.activeSlots) (g : C.slotFix a) :=
  (C.movingAut a).rangeRestrict g = 1 ∨
    (outcome C a ≠ none ∧
      (C.movingAut a).rangeRestrict g ∈ LocalBudget.inners _ (C.movingAut_full a))

omit [Nontrivial N.V] in
theorem permission (i : C.activeSlots) (g : C.slotFix (first C i)) :
    permitted C (first C i) g ↔
      (C.movingAut (first C i)).rangeRestrict g ∈ restriction C (first C i) (orbits C) := by
  unfold permitted restriction
  have self : (orbits C).embed ((orbits C).kind (first C i)) = first C i :=
    congrArg (orbits C).embed ((orbits C).kind_embed _)
  have eq : outcome C ((orbits C).embed ((orbits C).kind (first C i))) = none ↔
      outcome C (first C i) = none :=
    Iff.of_eq (congrArg (fun a => outcome C a = none) self)
  split
  · rename_i h
    simp [eq.mp h]
  rename_i r hr
  have hit : outcome C (first C i) ≠ none := fun h => Option.some_ne_none _ (hr.symm.trans (eq.mpr h))
  rw [and_iff_right hit]
  exact or_iff_right_of_imp fun h => h.symm ▸ Subgroup.one_mem _

def keptTest (g : N.G) (i : C.activeSlots) :=
  ¬compress C i → ¬refineSlot C (first C i) = true →
    permitted C (first C i) (stepAt C g i)

variable (c : CoverFacts) (main : GI.CFSG)

theorem kept_iff (i : C.activeSlots) :
    keptAt C i c main (orbits C) ↔ ¬compress C i ∧ ¬refineSlot C (first C i) = true := by
  apply and_congr_right
  intro _
  exact Option.not_isSome_iff_eq_none.symm.trans (not_congr (moving_iff C (orbits C) c main i))

theorem whole_iff {B : Type} [Group B] (f : B →* N.G) (g : B) :
    g ∈ allowed C c main (orbits C) f ↔ ∀ i, keptTest C (f g) i := by
  constructor
  · intro h i hi hf
    let x : Whole C c main (orbits C) := ⟨i,(kept_iff C c main i).mpr ⟨hi,hf⟩⟩
    exact (permission C i _).mpr (h _ x rfl)
  intro h j x hx
  subst j
  have t := (kept_iff C c main x.val).mp x.property
  exact (permission C x.val _).mp (h x.val t.1 t.2)

end Physical

end GI.LogSquared.Coordinates.Native
end
