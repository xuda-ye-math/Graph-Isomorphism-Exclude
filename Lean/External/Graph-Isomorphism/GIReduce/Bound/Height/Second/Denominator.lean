module

public import GIReduce.Bound.Height.Second.Split

@[expose] public section

/-!
# Identifying the transported denominators

For all three scheduled parts and for the full witness, the slice
assembled on the old two-copy frame is the inverse image of two
independent copies of the corresponding original slice.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)

def copyDenominator : Subgroup F.PairedGroup :=
  (F.numberedFiber.readMap (F.pairedMap B)).ker

theorem copyDenominator_iff (g : F.PairedGroup) :
    g ∈ F.copyDenominator B ↔ F.readLeft g ∈ B.group ∧ F.readRight g ∈ B.group := by
  change F.readPair g ∈ (F.pairedMap B).ker ↔ _
  rw [F.pairedMap_ker]
  rfl

theorem copyDenominator_mono {B U : Slice j.base} (h : B.group ≤ U.group) :
    F.copyDenominator B ≤ F.copyDenominator U := by
  intro g hg
  have p := (F.copyDenominator_iff B g).mp hg
  exact (F.copyDenominator_iff U g).mpr ⟨h p.1,h p.2⟩

variable (z : GeneratorCoset F.Fiber)

theorem original_part (b : Option Bool) :
    ((F.originalFrame z).partSlice b).group = F.copyDenominator (F.partSlice b) := by
  apply le_antisymm
  · intro g hg
    have hk : g ∈ F.pairedKernel :=
      (F.originalFrame z).witnessSlice_le ((F.originalFrame z).partSlice_le b hg)
    exact (F.copyDenominator_iff _ g).mpr ((F.original_part_iff z ⟨g,hk⟩ b).mp hg)
  intro g hg
  have hk := F.paired_full _ ((F.partSlice_le b).trans F.witnessSlice_le) hg
  exact (F.original_part_iff z ⟨g,hk⟩ b).mpr ((F.copyDenominator_iff _ g).mp hg)

theorem original_total :
    (F.originalFrame z).witnessSlice.group = F.copyDenominator F.witnessSlice := by
  apply le_antisymm
  · intro g hg
    have hk : g ∈ F.pairedKernel := (F.originalFrame z).witnessSlice_le hg
    exact (F.copyDenominator_iff _ g).mpr ((F.original_total_iff z ⟨g,hk⟩).mp hg)
  intro g hg
  have hk := F.paired_full _ F.witnessSlice_le hg
  exact (F.original_total_iff z ⟨g,hk⟩).mpr ((F.copyDenominator_iff _ g).mp hg)

theorem old_denominator :
    (F.originalPair z).cover.denominator = F.copyDenominator (Slice.start j.base) := rfl

theorem actual_denominator (hb : j.cover.denominator ≤ B.group) (hk : B.group ≤ F.kernel) :
    (F.pairedRequest B hb hk z).cover.denominator = F.copyDenominator B := rfl

end GI.Faithful.Ordinary.Frame
