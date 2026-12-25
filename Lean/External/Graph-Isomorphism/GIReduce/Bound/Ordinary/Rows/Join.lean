module

public import GIReduce.Bound.Ordinary.Product
public import GITheory.Bound.Rows.Location

@[expose] public section

/-!
# Projected factors of an ordinary kernel

The coordinate lifts imply pairwise commutation and generation.
These two conclusions persist on passing to an arbitrary quotient
of the denoted group. No independence of the new images is needed.
-/

namespace GI.Faithful.Ordinary.Frame

open Subgroup
open scoped commutatorElement

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem parts_commute (i l : Fin F.m) (h : i ≠ l) : ⁅F.Part i,F.Part l⁆ = ⊥ := by
  apply le_bot_iff.mp
  apply commutator_le.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [mem_bot,← F.value i x,← F.value l y]
  change ⁅F.project (F.lift i x),F.project (F.lift l y)⁆ = 1
  rw [← map_commutatorElement]
  refine (F.separate ⁅F.lift i x, F.lift l y⁆).mp ?_
  intro u
  rw [map_commutatorElement]
  by_cases he : i = u
  · subst u
    rw [F.different l i h.symm,commutatorElement_one_right]
  rw [F.different i u he,commutatorElement_one_left]

theorem project_mem (s : List (Fin F.m)) (k : F.kernel)
    (h : ∀ i, i ∉ s → F.factor i k = 1) :
    F.project k ∈ ⨆ i, F.Part i := by
  induction s generalizing k with
  | nil =>
    have he : F.project k = 1 := (F.separate _).mp fun i => h i List.not_mem_nil
    rw [he]
    exact Subgroup.one_mem _
  | cons i s ih =>
    have hl : F.project (F.lift i k) ∈ ⨆ l, F.Part l := by
      apply le_iSup F.Part i
      exact ⟨k,(F.value i k).symm⟩
    have hr := ih ((F.lift i k)⁻¹ * k) (by
      intro u hu
      rw [map_mul,map_inv]
      by_cases he : i = u
      · subst u
        rw [F.same,inv_mul_cancel]
      rw [F.different i u he,h u (by simp [Ne.symm he,hu]),inv_one,mul_one])
    rwa [map_mul,map_inv,mul_mem_cancel_left (Subgroup.inv_mem _ hl)] at hr

theorem join_parts : (⨆ i, F.Part i) = F.project.range := by
  apply le_antisymm
  · refine iSup_le fun i _ hx => ?_
    obtain ⟨k,rfl⟩ := hx
    exact ⟨F.lift i k,F.value i k⟩
  rintro _ ⟨k,rfl⟩
  exact F.project_mem (List.finRange _) k fun i hi => (hi (List.mem_finRange i)).elim

variable {G : Type*} [Group G] (f : j.cover.denote →* G)

abbrev imagePart (i : Fin F.m) := (F.Part i).map f

theorem images_commute (i l : Fin F.m) (h : i ≠ l) :
    ⁅F.imagePart f i,F.imagePart f l⁆ = ⊥ := by
  rw [imagePart,imagePart,← map_commutator,F.parts_commute i l h,Subgroup.map_bot]

theorem join_images :
    (⨆ i, F.imagePart f i) = F.kernel.map (f.comp j.cover.project) := by
  rw [← Subgroup.map_map,← Subgroup.map_iSup,F.join_parts,project,
    MonoidHom.range_comp,Subgroup.range_subtype]

theorem image_size (i : Fin F.m) : Nat.card (F.imagePart f i) ≤ Nat.card (F.Part i) :=
  Nat.card_le_card_of_surjective _ (f.subgroupMap_surjective (F.Part i))

theorem image_log (i : Fin F.m) :
    Nat.clog 2 (Nat.card (F.imagePart f i)) ≤ F.maxLog :=
  (Nat.clog_mono_right 2 (F.image_size f i)).trans (F.local_le i)

end GI.Faithful.Ordinary.Frame
