module

public import GIReduce.LogSquared.Coordinates.NativeRelabel

@[expose] public section

/-!
# Full natural permutation images at compressed slots
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open Equiv
variable [DecidableEq P] (hi : compress C i)

def letterPerm : C.slotFix i →* Perm (letters C i hi) :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (seven C i hi))).symm.toMonoidHom.comp
    ((MulAut.congr (model C i hi)).toMonoidHom.comp (C.movingAut i))

theorem letterPerm_conj (g : C.slotFix i) :
    (MulAut.conjNormal (letterPerm C i hi g) : MulAut (alternatingGroup (letters C i hi))) =
      MulAut.congr (model C i hi) (C.movingAut i g) :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (seven C i hi))).apply_symm_apply _

theorem letterPerm_inner (g : C.upperSection i) :
    letterPerm C i hi (C.upperFix i g) = (model C i hi (C.upperRead i g)).val := by
  apply (GI.Alternating.conjugation_bijective (seven C i hi)).injective
  rw [letterPerm_conj,Frame.Chief.movingAut_upper,MulAut.conjNormal_val]
  apply MulEquiv.ext
  intro x
  simp [MulAut.congr_apply,MulAut.conj_apply]

theorem letterPerm_full : alternatingGroup (letters C i hi) ≤ (letterPerm C i hi).range := by
  intro x hx
  obtain ⟨g,hg⟩ := ((model C i hi).surjective.comp (C.upperRead_onto i)) ⟨x,hx⟩
  exact ⟨_,(letterPerm_inner C i hi g).trans (congrArg Subtype.val hg)⟩

theorem letterPerm_eq_one (g : C.slotFix i) :
    letterPerm C i hi g = 1 ↔ C.movingAut i g = 1 := by
  rw [← (GI.Alternating.conjugation_bijective (seven C i hi)).injective.eq_iff,
    letterPerm_conj,map_one,map_eq_one_iff _ (MulAut.congr _).injective]

theorem letterMove_stabilizer (i : C.activeSlots) (hi : compress C i)
    (g : C.slotFix i) :
    letterMove C g.val i i (C.slot_fixed i g) hi hi =
      (letterPerm C i hi g)⁻¹ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (seven C i hi))
  rw [letterMove_equiv,letterQuotient,C.movingAt_stabilizer,
    ← GI.Alternating.conjugation_eq,map_inv,letterPerm_conj]
  rfl




end Native
end

end GI.LogSquared.Coordinates

