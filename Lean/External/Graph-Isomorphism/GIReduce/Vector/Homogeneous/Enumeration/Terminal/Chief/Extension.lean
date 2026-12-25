module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rosters
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Observed

@[expose] public section

/-!
# Extension to the stabilizer images

The projective action of a fixed slot descends to its automorphism
image and, in the recognized case, to the natural permutation image.
Only projective comparisons use the right inverse. Any word with the
specified reading gives the same action up to a scalar.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (i : C.activeSlots)

section

variable {G : Type} [Group G] (π : C.slotFix i →* G) (hk : π.ker ≤ (C.movingAut i).ker)

omit [DecidableEq P] in
include hk in
theorem movingKernel : Normalized.ScalarKernel (C.fixedAction i) π.rangeRestrict :=
  fun g hg => C.fixedKernel i g (hk (show g ∈ π.ker from congrArg Subtype.val hg))

def movingImage : ProjectiveRight N.powerBase.K π.range (C.movingSpace i) :=
  Normalized.descend (C.fixedAction i) π.rangeRestrict
    (Function.surjInv π.rangeRestrict_surjective) (Function.rightInverse_surjInv _)
    (C.movingKernel i π hk)

omit [DecidableEq P] in
theorem movingImage_factor (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, (C.movingImage i π hk).act (π.rangeRestrict g) v =
      (c : N.powerBase.K) • (C.fixedAction i).act g v :=
  Normalized.proportional (C.fixedAction i) π.rangeRestrict (C.movingKernel i π hk)
    (Function.rightInverse_surjInv π.rangeRestrict_surjective (π.rangeRestrict g))

end

variable (main : GI.CFSG.Factors) (hi : C.needsLetters i)

omit [Nontrivial N.V] in
theorem letterKernel : (C.letterPerm i main hi).ker ≤ (C.movingAut i).ker :=
  fun g hg => (C.letterPerm_eq_one i main hi g).mp hg

def letterExtension : (C.alternatingSlot main i hi).Extension (C.letterPerm i main hi).range where
  full := C.letterPerm_full i main hi
  τ := C.movingImage i (C.letterPerm i main hi) (C.letterKernel i main hi)
  agrees x := by
    let e := C.letterModel i main hi
    obtain ⟨u,rfl⟩ := (e.surjective.comp (C.upperRead_onto i)) x
    let g := C.upperFix i u
    have he : Subgroup.inclusion (C.letterPerm_full i main hi)
        (e (C.upperRead i u)) = (C.letterPerm i main hi).rangeRestrict g :=
      Subtype.ext (C.letterPerm_inner i main hi u).symm
    obtain ⟨b,hb⟩ := C.movingImage_factor i _ (C.letterKernel i main hi) g
    obtain ⟨c,hc⟩ := C.fixedInner i u
    refine ⟨b*c,fun v => ?_⟩
    change (C.movingImage i _ (C.letterKernel i main hi)).act
      (Subgroup.inclusion (C.letterPerm_full i main hi) (e (C.upperRead i u))) v =
      _ • (C.movingAction i).act (e.symm (e (C.upperRead i u))) v
    rw [he,hb,e.symm_apply_apply,Units.val_mul,mul_smul]
    exact congrArg ((b : N.powerBase.K) • ·) (hc v)

open scoped Classical in
def plainExtension :
    Normalized N.powerBase.K (C.movingAut i).range (FourthPower.Space N.powerBase.K (C.movingSpace i)) :=
  (Normalized.ofProjective (C.movingImage i (C.movingAut i) le_rfl)).onFourth

omit [DecidableEq P] in
theorem plainExtension_factor (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, (C.plainExtension i).act ((C.movingAut i).rangeRestrict g) v =
      (c : N.powerBase.K) • fourth N.powerBase.K ((C.fixedAction i).act g) v := by
  classical
  obtain ⟨c,hc⟩ := Normalized.quotient_factor (C.fixedAction i)
    (C.movingAut i).rangeRestrict (Function.surjInv (C.movingAut i).rangeRestrict_surjective)
    (Function.rightInverse_surjInv _) (C.movingKernel i (C.movingAut i) le_rfl) g
  exact ⟨c ^ 4,Normalized.fourth_scale _ _ c hc⟩

end GI.Vector.Affine.Frame.Chief

end
