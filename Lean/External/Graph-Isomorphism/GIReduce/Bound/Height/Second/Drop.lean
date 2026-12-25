module

public import GIReduce.Bound.Height.Second.Mass

@[expose] public section

/-!
# Strict potential decrease on both final upper jobs

Each direct upper coordinate is exactly the corresponding parent
coordinate modulo its terminal residual. The paired frame only
duplicates such coordinates. Their height and mass bounds do not
need a subgroup-closure or classification assumption.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks

variable {d : ℕ} {j : Internal d} (F : Frame j) (i : Fin F.m)

noncomputable abbrev directRead : F.kernel →* F.direct.Part i := F.direct.localMap i

theorem directRead_onto : Function.Surjective (F.directRead i) := F.direct.localOnto i

theorem direct_local_ker :
    (F.directRead i).ker =
      ((QuotientGroup.mk' (GI.Height.terminal (F.Part i))).comp (F.localMap i)).ker := by
  ext k
  change F.direct.localMap i k = 1 ↔ F.upperMap k i = 1
  have he : F.direct.localMap i k = 1 ↔ (F.lift i k).val ∈ F.witnessSlice.group := by
    have h : F.direct.localMap i k = 1 ↔
        F.witnessSlice.cover.project (F.lift i k).val = 1 := by
      erw [F.descended_value _ F.bundled_witness]
      exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
    exact h.trans (QuotientGroup.eq_one_iff _)
  rw [he]
  refine ⟨fun h => ?_,F.lift_witness i k⟩
  have hp := (F.witnessSlice_iff _).mp h i
  rw [show F.localMap i (F.lift i k) = F.localMap i k from Subtype.ext (F.same i k)] at hp
  exact (QuotientGroup.eq_one_iff _).mpr hp

noncomputable def direct_local : F.direct.Part i ≃* F.Upper i :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (F.directRead_onto i)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (F.direct_local_ker i)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        ((QuotientGroup.mk'_surjective _).comp (F.localOnto i))))

theorem direct_unit (hi : Nontrivial (F.direct.Part i)) :
    potential (F.direct.Part i) + 1 ≤ F.taskPotential := by
  have h : height (F.direct.Part i) ≤ height (F.Part i) - 1 :=
    (height.congr (F.direct_local i)).le.trans (F.upper_height i)
  have hp : 0 < height (F.Part i) := by
    have hv := height.positive (F.direct.Part i)
    omega
  have he := potential.unit hi (h.trans_lt (Nat.sub_lt hp Nat.one_pos))
    (F.upper_part_mass _ F.bundled_witness i)
  exact (le_sub_iff_add_le.mp he).trans (F.part_potential i)

theorem direct_lower (h : 0 < F.direct.taskMass) :
    F.direct.taskPotential + 1 ≤ F.taskPotential :=
  le_sub_iff_add_le.mp (F.direct.positive_potential_le h
    (fun i hi => le_sub_iff_add_le.mpr (F.direct_unit i hi)))

theorem direct_step (h : 0 < F.direct.taskMass) : Label.Step F.direct.taskLabel F.taskLabel :=
  F.task_step _ h fun i hi => (add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1)).trans
    (F.direct_unit i hi)

variable (z : GeneratorCoset F.Fiber)

theorem paired_unit (a : Fin (F.paired z).m) (ha : Nontrivial ((F.paired z).Part a)) :
    potential ((F.paired z).Part a) + 1 ≤ F.taskPotential := by
  obtain ⟨e⟩ := F.paired_part _ F.bundled_witness z a
  rw [potential.congr e]
  exact F.direct_unit _ (e.injective.nontrivial)

theorem paired_lower (h : 0 < (F.paired z).taskMass) :
    (F.paired z).taskPotential + 1 ≤ F.taskPotential :=
  le_sub_iff_add_le.mp ((F.paired z).positive_potential_le h
    (fun i hi => le_sub_iff_add_le.mpr (F.paired_unit z i hi)))

theorem paired_step (h : 0 < (F.paired z).taskMass) : Label.Step (F.paired z).taskLabel F.taskLabel :=
  F.task_step _ h fun i hi => (add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1)).trans
    (F.paired_unit z i hi)

end GI.Faithful.Ordinary.Frame
