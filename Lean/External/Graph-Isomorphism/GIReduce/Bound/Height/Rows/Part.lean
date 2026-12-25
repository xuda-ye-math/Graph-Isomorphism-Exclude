module

public import GIReduce.Bound.Height.Rows.Marked

@[expose] public section

/-!
# Identifying the kernel on each scheduled part

On the witness, killing all simple coordinates cuts out the
abelian part. On one perfect part the active coordinates suffice
to recover the entire element modulo the old denominator.
-/

namespace GI.Height.Compute.Enumeration

open Function

variable {G H : Type} [Group G] [Group H] {π : G →* H} {n : ℕ}

theorem piece_iff (e : Enumeration π n) (hπ : Surjective π) (h : Layer H)
    (b : Option Bool) (x : G) :
    π x ∈ piece H b ↔ (b.isSome → π x ∈ commutator H) ∧
      ∀ i, some (late (e.target i)) ≠ b → e.p i x = 1 := by
  rw [h.mem_piece]
  refine and_congr_right' ⟨fun he i hi => ?_,fun he T _ _ _ p hp ht => ?_⟩
  · rw [← e.coordinate_apply hπ]
    exact he _ _ (e.coordinate_onto hπ i) hi
  obtain ⟨i,f,hf⟩ := e.coordinate_complete hπ p hp
  rw [← hf,e.coordinate_apply hπ,he i (by rwa [late_congr f]),map_one]

end GI.Height.Compute.Enumeration

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j)

noncomputable def partPre (b : Option Bool) : Subgroup F.Total :=
  (show Subgroup j.cover.group from (F.partSlice b).group).subgroupOf F.Total

instance partPre_normal (b : Option Bool) : (F.partPre b).Normal :=
  (F.partSlice b).normal.subgroupOf _

theorem partPre_iff (b : Option Bool) (w : F.Total) :
    w ∈ F.partPre b ↔
      (b.isSome → ∀ i, (F.filtration i).projection (F.localize i w) ∈
        commutator (GI.Height.terminal (F.Part i))) ∧
      ∀ a : F.Axis, some (F.axisLate a) ≠ b → F.axisMap a w = 1 := by
  have he (i : Fin F.m) :
      F.localMap i (F.fromTotal w) ∈ part (F.Part i) b ↔
      (b.isSome → (F.filtration i).projection (F.localize i w) ∈
        commutator (GI.Height.terminal (F.Part i))) ∧
      ∀ a : (F.factors i).Index, some (F.axisLate ⟨i,a⟩) ≠ b → F.axisMap ⟨i,a⟩ w = 1 := by
    let q := (F.filtration i).projection
    have ht := (F.witnessEnumeration i).piece_iff
      ((F.filtration i).projection_onto (F.localOnto i)) (terminal_layer _) b (F.localize i w)
    refine Iff.trans (Subgroup.mem_map_iff_mem (GI.Height.terminal (F.Part i)).subtype_injective
      (x := q (F.localize i w))) (ht.trans ?_)
    exact and_congr_right' (forall_congr' fun a => by rw [F.axisLate_eq]; rfl)
  change (F.fromTotal w).val ∈ (F.partSlice b).group ↔ _
  rw [F.partSlice_iff]
  exact ⟨fun hm => ⟨fun hb i => ((he i).mp (hm i)).1 hb,
      fun a => ((he a.1).mp (hm a.1)).2 a.2⟩,
    fun h i => (he i).mpr ⟨fun hb => h.1 hb i,fun a => h.2 ⟨i,a⟩⟩⟩

theorem axes_zero (w : F.Total) :
    (∀ a, F.axisMap a w = 1) ↔ w ∈ F.partPre none := by
  rw [F.partPre_iff]
  simp

theorem denominator_axis (w : F.Total) (hw : j.cover.project w.val = 1) (x : F.Axis) :
    F.axisMap x w = 1 :=
  (F.axes_zero w).mpr (F.partSlice_full none (j.cover.ker_project.le hw)) x

theorem active_zero (b : Bool) {w : F.Total} (hw : w ∈ F.partPre (some b)) :
    (∀ a : F.Active b, F.axisMap a.val w = 1) ↔ j.cover.project w.val = 1 := by
  refine ⟨fun ha => ?_,fun h a => F.denominator_axis w h _⟩
  have hz : w ∈ F.partPre none := by
    apply (F.axes_zero w).mp
    intro a
    by_cases he : F.axisLate a = b
    · exact ha ⟨a,he⟩
    exact ((F.partPre_iff _ _).mp hw).2 a (fun h => he (Option.some.inj h))
  have hs : w.val ∈ (F.partSlice (some false)).group ⊔ (F.partSlice (some true)).group := by
    cases b
    · exact (show (F.partSlice (some false)).group ≤ _ from le_sup_left) hw
    exact (show (F.partSlice (some true)).group ≤ _ from le_sup_right) hw
  exact j.cover.ker_project.ge (F.scheduled_center.le ⟨hs,hz⟩)

end GI.Faithful.Ordinary.Frame
