module

public import GIReduce.Bound.Height.Sections

@[expose] public section

/-!
# The upper quotient strictly lowers the kernel height

Modulo the assembled witness the kernel is the product of the
individual upper quotients. Every nontrivial coordinate drops by
at least one level. The bound also holds for empty frames by using
natural subtraction at height zero.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev Upper (i : Fin F.m) := F.Part i ⧸ GI.Height.terminal (F.Part i)

noncomputable def upperMap : F.kernel →* (∀ i, F.Upper i) :=
  MonoidHom.pi fun i =>
    (QuotientGroup.mk' (GI.Height.terminal (F.Part i))).comp (F.localMap i)

theorem upper_onto : Surjective F.upperMap := by
  intro v
  choose w hw using fun i => QuotientGroup.mk'_surjective _ (v i)
  obtain ⟨k,hk⟩ := F.components_surjective w
  refine ⟨k,funext fun i => ?_⟩
  exact (congrArg (QuotientGroup.mk' _) (congrFun hk i)).trans (hw i)

noncomputable abbrev witnessOnKernel : Subgroup F.kernel :=
  (show Subgroup j.cover.group from F.witnessSlice.group).subgroupOf F.kernel

instance witnessOnKernel_normal : F.witnessOnKernel.Normal := F.witnessSlice.normal.subgroupOf _

theorem upper_kernel : F.upperMap.ker = F.witnessOnKernel := by
  ext k
  change F.upperMap k = 1 ↔ k.val ∈ F.witnessSlice.group
  rw [F.witnessSlice_iff]
  exact ⟨fun h i => (QuotientGroup.eq_one_iff _).mp (congrFun h i),
    fun h => funext fun i => (QuotientGroup.eq_one_iff _).mpr (h i)⟩

noncomputable def upperProduct :
    (F.kernel ⧸ F.witnessOnKernel) ≃* (∀ i, F.Upper i) :=
  (QuotientGroup.quotientMulEquivOfEq F.upper_kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F.upperMap F.upper_onto)

noncomputable def kernelHeight := Finset.univ.sup fun i => (F.filtration i).levels

theorem kernelHeight_eq : F.kernelHeight = height F.project.range := by
  rw [height.congr F.product,height.pi]
  exact Finset.sup_congr rfl (fun i _ => F.filtration_height i)

theorem upper_height (i : Fin F.m) : height (F.Upper i) ≤ height (F.Part i) - 1 := by
  cases subsingleton_or_nontrivial (F.Part i) with
  | inl h =>
    exact (height.quotient (GI.Height.terminal (F.Part i))).trans (by
      rw [(height.zero _).mpr h])
  | inr h =>
    have hl : height (F.Upper i) < height (F.Part i) := (residual.last (F.Part i)).2.2.2
    omega

theorem upper_bound :
    height (F.kernel ⧸ F.witnessOnKernel) ≤ F.kernelHeight - 1 := by
  rw [height.congr F.upperProduct,height.pi]
  exact Finset.sup_le (fun i _ => (F.upper_height i).trans
    (Nat.sub_le_sub_right ((F.filtration_height i).ge.trans
      (Finset.le_sup (f := fun i => (F.filtration i).levels) (Finset.mem_univ i))) _))

theorem kernelHeight_pos (h : j.cover.denominator < F.kernel) : 0 < F.kernelHeight := by
  have hn : F.project.range ≠ ⊥ := by
    intro he
    have hle : F.kernel.map j.cover.project = ⊥ := by
      unfold project at he
      rwa [MonoidHom.range_comp,Subgroup.subtype_range] at he
    exact h.not_ge (((Subgroup.map_eq_bot_iff _).mp hle).trans j.cover.ker_project.le)
  have : Nontrivial F.project.range := F.project.range.nontrivial_iff_ne_bot.mpr hn
  rw [F.kernelHeight_eq]
  exact height.positive _

theorem upper_drop (h : j.cover.denominator < F.kernel) :
    height (F.kernel ⧸ F.witnessOnKernel) < height F.project.range := by
  rw [← F.kernelHeight_eq]
  exact F.upper_bound.trans_lt (Nat.sub_lt (F.kernelHeight_pos h) Nat.one_pos)

theorem witness_strict (h : j.cover.denominator < F.kernel) :
    j.cover.denominator < F.witnessSlice.group := by
  apply lt_of_le_not_ge F.witnessSlice_full
  intro he
  have hk : F.witnessOnKernel = F.project.ker := by
    have heq := le_antisymm he F.witnessSlice_full
    exact congrArg (fun N => N.subgroupOf F.kernel) (heq.trans j.cover.ker_project.symm)
  have e := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivRange F.project)
  exact (F.upper_drop h).ne (height.congr e)

end GI.Faithful.Ordinary.Frame

