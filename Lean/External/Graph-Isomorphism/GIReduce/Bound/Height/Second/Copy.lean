module

public import GIReduce.Bound.Height.Align.Central

@[expose] public section

/-!
# Keeping the original local groups in the doubled upper job

Only the old denominator is installed at first. Each occupied original
slot occurs twice, without recomputing its height after removing the
first perfect part. Reading a copied factor has the same kernel as
reading the corresponding original factor on its side of the pair.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem bundled_start : F.Bundled (Slice.start j.base) :=
  ⟨_,F.bundle_bot.symm⟩

abbrev originalPair (z : GeneratorCoset F.Fiber) :=
  F.pairedRequest (Slice.start j.base) F.bundled_start.full F.bundled_start.inside z

abbrev originalFrame (z : GeneratorCoset F.Fiber) : Frame (F.originalPair z) :=
  F.pairedFrame (Slice.start j.base) F.bundled_start z

theorem original_top (ht : F.top.ker = F.kernel) (z : GeneratorCoset F.Fiber) :
    (F.originalFrame z).top.ker = (F.originalFrame z).kernel :=
  F.paired_top_kernel _ _ z ht.ge

theorem original_descended (i : Fin F.m) (k : F.kernel) :
    F.descended (Slice.start j.base) F.bundled_start i k = F.factor i k :=
  (F.descended_value _ F.bundled_start i k).symm.trans (F.value i k)

def sideKernel (a : F.Both) : F.pairedKernel →* F.kernel :=
  Sum.elim (fun _ => (MonoidHom.fst _ _).comp F.kernelPair.toMonoidHom)
    (fun _ => (MonoidHom.snd _ _).comp F.kernelPair.toMonoidHom) a

theorem sideKernel_onto (a : F.Both) : Function.Surjective (F.sideKernel a) := by
  intro x
  cases a with
  | inl i => exact ⟨F.kernelPair.symm (x,1),congrArg Prod.fst (F.kernelPair.apply_symm_apply _)⟩
  | inr i => exact ⟨F.kernelPair.symm (1,x),congrArg Prod.snd (F.kernelPair.apply_symm_apply _)⟩

abbrev copyFactor := F.bothFactor (Slice.start j.base) F.bundled_start

theorem copyFactor_iff (a : F.Both) (k : F.pairedKernel) :
    F.copyFactor a k = 1 ↔ F.factor (F.undouble a) (F.sideKernel a k) = 1 := by
  rw [copyFactor,← map_eq_one_iff _ (F.readQuotient_injective _ F.bundled_start.inside)]
  cases a with
  | inl i =>
    rw [F.bothFactor_left,Prod.ext_iff]
    exact (and_iff_left rfl).trans (iff_of_eq (congrArg (· = 1) (F.original_descended i _)))
  | inr i =>
    rw [F.bothFactor_right,Prod.ext_iff]
    exact (and_iff_right rfl).trans (iff_of_eq (congrArg (· = 1) (F.original_descended i _)))

def copyRead (a : F.Both) := (F.localMap (F.undouble a)).comp (F.sideKernel a)

theorem copyRead_onto (a : F.Both) : Function.Surjective (F.copyRead a) :=
  (F.localOnto _).comp (F.sideKernel_onto a)

theorem copyRead_ker (a : F.Both) :
    (F.copyFactor a).rangeRestrict.ker = (F.copyRead a).ker := by
  ext k
  rw [MonoidHom.ker_rangeRestrict,MonoidHom.mem_ker,F.copyFactor_iff,MonoidHom.mem_ker]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end GI.Faithful.Ordinary.Frame
