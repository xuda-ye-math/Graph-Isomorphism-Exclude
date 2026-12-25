module

public import GIReduce.Bound.Height.Second.Target

@[expose] public section

/-!
# Charging copies to the original frame

A two-copy job counts every occupied slot twice. A quotient never
increases local mass. The unchanged two-copy frame used temporarily
during the second stage has the same potential ceiling as its parent.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (z : GeneratorCoset F.Fiber)

theorem duplicate_le (f : Fin F.m → ℕ) :
    ∑ i : Fin F.pairedCount, f (F.undouble (F.numbering.symm i)) ≤ 2 * ∑ i, f i := by
  have h : ∑ i : F.occupied, f i.val ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  have he := Fintype.sum_equiv F.numbering.symm
    (fun i => f (F.undouble (F.numbering.symm i))) (fun a => f (F.undouble a)) (fun _ => rfl)
  rw [he,Fintype.sum_sum_type,two_mul]
  exact Nat.add_le_add h h

theorem original_mass_le : (F.originalFrame z).taskMass ≤ 2 * F.taskMass := by
  apply le_trans _ (F.duplicate_le (fun i => mass (F.Part i)))
  exact Finset.sum_le_sum (fun i _ => (F.original_mass z i).le)

theorem original_potential : (F.originalFrame z).taskPotential ≤ F.taskPotential := by
  apply potential_le _ F.potential_nonneg
  exact fun i _ => (potential.congr (F.originalEquiv z i)).le.trans (F.part_potential _)

variable (B : Slice j.base) (h : F.Bundled B)

theorem upper_read (i : Fin F.m) :
    ∃ f : F.Part i →* (F.upperFrame B h).Part i, Function.Surjective f := by
  let p := lower B h.full
  have hm (x : F.Part i) : p x.val ∈ (F.upperFrame B h).Part i := by
    obtain ⟨k,hk⟩ := F.localOnto i x
    exact ⟨k,congrArg (fun y : F.Part i => p y.val) hk⟩
  exact ⟨(p.comp (F.Part i).subtype).codRestrict _ hm,by
    rintro ⟨y,k,rfl⟩
    exact ⟨F.localMap i k,rfl⟩⟩

theorem upper_part_mass (i : Fin F.m) :
    mass ((F.upperFrame B h).Part i) ≤ mass (F.Part i) := by
  obtain ⟨f,hf⟩ := F.upper_read B h i
  exact mass.image f hf

theorem upper_taskMass : (F.upperFrame B h).taskMass ≤ F.taskMass :=
  Finset.sum_le_sum (fun i _ => F.upper_part_mass B h i)

theorem double_taskMass : (F.pairedFrame B h z).taskMass ≤ 2 * F.taskMass := by
  apply le_trans _ (F.duplicate_le (fun i => mass (F.Part i)))
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨e⟩ := F.paired_part B h z i
  exact (mass.congr e).le.trans (F.upper_part_mass B h _)

end GI.Faithful.Ordinary.Frame
