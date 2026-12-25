module

public import GIReduce.Bound.Height.Pair.Parts

@[expose] public section

/-!
# Exact agreement of the upper heights

Every occupied coordinate occurs on both sides. Empty positions
in the original frame have trivial projection by the pointwise
axiom. Hence the paired upper call has exactly the same kernel
height as the first upper call.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)
    (z : GeneratorCoset F.Fiber)

theorem local_height (a : Fin F.m) : height (F.Part a) ≤ F.kernelHeight :=
  (F.filtration_height a).ge.trans (Finset.le_sup
    (f := fun i => (F.filtration i).levels) (Finset.mem_univ a))

theorem kernelHeight_le {t : ℕ} (ht : ∀ a, height (F.Part a) ≤ t) : F.kernelHeight ≤ t :=
  Finset.sup_le fun a _ => (F.filtration_height a).le.trans (ht a)

theorem empty_slot (a : Fin F.m) (ha : a ∉ F.occupied) : height (F.Part a) = 0 := by
  rw [height.zero]
  have he : ∀ x : F.Part a, x = 1 := by
    rintro ⟨y,k,rfl⟩
    exact Subtype.ext (F.pointwise a k fun x hx => (ha ((F.occupied_iff _).mpr ⟨x,hx⟩)).elim)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem paired_height : (F.pairedFrame B h z).kernelHeight = (F.upperFrame B h).kernelHeight := by
  apply le_antisymm
  · apply kernelHeight_le
    intro a
    obtain ⟨e⟩ := F.paired_part B h z a
    exact (height.congr e).le.trans ((F.upperFrame B h).local_height _)
  apply kernelHeight_le
  intro i
  by_cases hi : i ∈ F.occupied
  · let a : F.Both := .inl ⟨i,hi⟩
    obtain ⟨e⟩ := F.paired_part B h z (F.numbering a)
    have he : height ((F.pairedFrame B h z).Part (F.numbering a)) =
        height ((F.upperFrame B h).Part (F.undouble (F.numbering.symm (F.numbering a)))) :=
      height.congr e
    rw [F.numbering.symm_apply_apply] at he
    exact he.ge.trans ((F.pairedFrame B h z).local_height (F.numbering a))
  rw [(F.upperFrame B h).empty_slot i hi]
  exact Nat.zero_le _

noncomputable abbrev paired (z : GeneratorCoset F.Fiber) := F.pairedFrame F.witnessSlice F.bundled_witness z

theorem paired_bound : (F.paired z).kernelHeight ≤ F.kernelHeight - 1 :=
  (F.paired_height _ F.bundled_witness z).le.trans F.direct_height

theorem paired_drop (ht : j.cover.denominator < F.kernel) :
    (F.paired z).kernelHeight < F.kernelHeight :=
  (F.paired_height _ F.bundled_witness z).le.trans_lt (F.direct_drop ht)

end GI.Faithful.Ordinary.Frame
