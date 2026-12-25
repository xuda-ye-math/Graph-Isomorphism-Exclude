module

public import GIReduce.Bound.Height.Second.Coordinates

@[expose] public section

/-!
# Simultaneous membership on both copies

An unoccupied slot has trivial projection. Quantification over the
two occupied copies therefore recovers all the original constraints
on the first and the second coordinate separately.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem occupied_all (A : ∀ i, Subgroup (F.Part i)) (k : F.kernel) :
    (∀ i : F.occupied, F.localMap i k ∈ A i) ↔ ∀ i, F.localMap i k ∈ A i := by
  refine ⟨fun h i => ?_,fun h i => h i⟩
  by_cases hi : i ∈ F.occupied
  · exact h ⟨i,hi⟩
  have he : F.localMap i k = 1 :=
    Subtype.ext (F.pointwise i k (fun y hy => (hi ((F.occupied_iff i).mpr ⟨y,hy⟩)).elim))
  rw [he]
  exact (A i).one_mem

theorem split_both (A : ∀ i, Subgroup (F.Part i)) (k : F.pairedKernel) :
    (∀ a, F.localMap (F.undouble a) (F.sideKernel a k) ∈ A (F.undouble a)) ↔
      (∀ i, F.localMap i (F.kernelPair k).1 ∈ A i) ∧
      (∀ i, F.localMap i (F.kernelPair k).2 ∈ A i) := by
  rw [← F.occupied_all A,← F.occupied_all A]
  refine ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,?_⟩
  rintro ⟨hl,hr⟩ (i|i)
  · exact hl i
  exact hr i

theorem split_numbered (P : F.Both → Prop) :
    (∀ i, P (F.numbering.symm i)) ↔ ∀ a, P a :=
  F.numbering.symm.surjective.forall.symm

variable (z : GeneratorCoset F.Fiber) (k : F.pairedKernel)

theorem original_part_iff (b : Option Bool) :
    k.val ∈ ((F.originalFrame z).partSlice b).group ↔
      (F.kernelPair k).1.val ∈ (F.partSlice b).group ∧
      (F.kernelPair k).2.val ∈ (F.partSlice b).group := by
  apply ((F.originalFrame z).partSlice_iff b k).trans
  apply (F.split_numbered (fun a =>
    (F.copyFactor a).rangeRestrict k ∈ part (F.copyFactor a).range b)).trans
  apply (forall_congr' (fun a => F.copy_part a b k)).trans
  exact (F.split_both (fun i => part (F.Part i) b) k).trans (and_congr
    (F.partSlice_iff b _).symm (F.partSlice_iff b _).symm)

theorem original_total_iff :
    k.val ∈ (F.originalFrame z).witnessSlice.group ↔
      (F.kernelPair k).1.val ∈ F.witnessSlice.group ∧
      (F.kernelPair k).2.val ∈ F.witnessSlice.group := by
  apply ((F.originalFrame z).witnessSlice_iff k).trans
  apply (F.split_numbered (fun a =>
    (F.copyFactor a).rangeRestrict k ∈ GI.Height.terminal (F.copyFactor a).range)).trans
  apply (forall_congr' (fun a => F.copy_terminal a k)).trans
  exact (F.split_both (fun i => GI.Height.terminal (F.Part i)) k).trans (and_congr
    (F.witnessSlice_iff _).symm (F.witnessSlice_iff _).symm)

end GI.Faithful.Ordinary.Frame
