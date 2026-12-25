module

public import GIReduce.LogSquared.Coordinates.RowDigits
public import GIReduce.Table.SingleExponential.Complement

@[expose] public section

/-! # A generator presentation of the complementary kernel at any natural factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.SingleExponential GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine Module
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    (hi : compress C i) (B : Finset (letters C i hi))

namespace Physical

def upperLetters : C.upperSection i →* alternatingGroup (letters C i hi) :=
  (model C i hi).toMonoidHom.comp (C.upperRead i)

def fixedUpper :=
  fixedLetters (N.numberedDomain.restrict (C.upperSection i)) (C.upperGenerators i)
    (upperLetters C i hi) B

theorem fixedUpper_image :
    listGroup ((fixedUpper C i hi B).map (upperLetters C i hi)) = Alternating.unused B :=
  fixedLetters_image _ _ _ _ (C.upperGenerators_top i)
    ((model C i hi).surjective.comp (C.upperRead_onto i))

variable [Nontrivial N.V]

def matrices :=
  (fixedUpper C i hi B).map fun g =>
    (C.activeLift i (C.upperFix i g)).restrictScalars (ZMod p)

def kernelRows :=
  Partial.equalizer N.coords.endomorphisms (C.activeAlgebra i)
    (GI.Vector.Affine.Matrix.adjoin N.coords.endomorphisms (matrices C i hi B))

theorem scaled (g : C.upperSection i) :
    Partial.Scaled (C.readActive i) (alternatingSlot C i hi).ρ
      (upperLetters C i hi g) ((C.activeLift i (C.upperFix i g)).restrictScalars (ZMod p)) := by
  obtain ⟨c,hc⟩ := C.fixedInner i g
  have he : ((C.activeMotion i).act (C.upperFix i g)).toLinearMap =
      (c : N.powerBase.K) • ((alternatingSlot C i hi).ρ.act (upperLetters C i hi g)).toLinearMap := by
    apply LinearMap.ext
    intro v
    change (C.fixedAction i).act (C.upperFix i g) v =
      (c : N.powerBase.K) • (C.movingAction i).act
        ((model C i hi).symm (model C i hi (C.upperRead i g))) v
    rw [hc,MulEquiv.symm_apply_apply]
  obtain ⟨a,ha⟩ := C.activeLift_spec i (C.upperFix i g)
  refine ⟨a*c,?_⟩
  rw [ha,he,Frame.Chief.readActive,Units.val_mul,mul_smul,map_smul]

end Physical

end GI.LogSquared.Coordinates.Native
end
