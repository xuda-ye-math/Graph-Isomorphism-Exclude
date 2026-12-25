module

public import GIReduce.Bound.Height.Second.Copy

@[expose] public section

/-!
# Natural identification of both copies

The isomorphism sends every actual lifted coordinate to the original
coordinate, not just to an abstract isomorphic group. This identifies
the scheduled parts and the entire witness inside the pair cover.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Both)

noncomputable def copyEquiv : (F.copyFactor a).range ≃* F.Part (F.undouble a) :=
  (QuotientGroup.quotientKerEquivOfSurjective _
    (F.copyFactor a).rangeRestrict_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (F.copyRead_ker a)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (F.copyRead_onto a)))

theorem copy_value (k : F.pairedKernel) :
    F.copyEquiv a ((F.copyFactor a).rangeRestrict k) = F.copyRead a k := by
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (F.copyFactor a).rangeRestrict_surjective
  have he : e.symm ((F.copyFactor a).rangeRestrict k) = QuotientGroup.mk k :=
    e.symm_apply_apply (QuotientGroup.mk k)
  exact congrArg (fun x => QuotientGroup.quotientKerEquivOfSurjective _ (F.copyRead_onto a)
    (QuotientGroup.quotientMulEquivOfEq (F.copyRead_ker a) x)) he

theorem copy_part (b : Option Bool) (k : F.pairedKernel) :
    (F.copyFactor a).rangeRestrict k ∈ part (F.copyFactor a).range b ↔
      F.localMap (F.undouble a) (F.sideKernel a k) ∈ part (F.Part (F.undouble a)) b := by
  change _ ↔ F.copyRead a k ∈ _
  rw [← F.copy_value,← part_equiv (F.copyEquiv a)]
  exact (Subgroup.mem_map_iff_mem (F.copyEquiv a).injective).symm

theorem copy_terminal (k : F.pairedKernel) :
    (F.copyFactor a).rangeRestrict k ∈ GI.Height.terminal (F.copyFactor a).range ↔
      F.localMap (F.undouble a) (F.sideKernel a k) ∈ GI.Height.terminal (F.Part (F.undouble a)) := by
  change _ ↔ F.copyRead a k ∈ _
  rw [← F.copy_value,← terminal_equiv (F.copyEquiv a)]
  exact (Subgroup.mem_map_iff_mem (F.copyEquiv a).injective).symm

variable (z : GeneratorCoset F.Fiber)

noncomputable def originalEquiv (i : Fin (F.originalFrame z).m) :
    (F.originalFrame z).Part i ≃* F.Part (F.undouble (F.numbering.symm i)) :=
  F.copyEquiv (F.numbering.symm i)

theorem original_height (i : Fin (F.originalFrame z).m) :
    height ((F.originalFrame z).Part i) = height (F.Part (F.undouble (F.numbering.symm i))) :=
  height.congr (F.originalEquiv z i)

theorem original_mass (i : Fin (F.originalFrame z).m) :
    mass ((F.originalFrame z).Part i) = mass (F.Part (F.undouble (F.numbering.symm i))) :=
  mass.congr (F.originalEquiv z i)

end GI.Faithful.Ordinary.Frame
