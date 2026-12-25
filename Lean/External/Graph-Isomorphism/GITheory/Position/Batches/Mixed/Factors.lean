module

public import GITheory.Position.Batches.Mixed.Letters

@[expose] public section

/-!
# Reducing a supported subgroup to its independent factors

Remove one entire letter type at a time by restriction. The residual
element is still supported in the original subset and has one fewer
potentially active letter type. This proves a subgroup test using only
local elements and the separate supported alternating factors.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) {B C : Finset X}

theorem batch_mono (h : B ⊆ C) : A.batch B ≤ A.batch C :=
  fun _ hg x hx => hg x (fun h' => hx (h h'))

theorem full_clip (g : A.ambient) (i : ι) :
    clip g.val (A.fiber i) (A.stable_fiber (A.color_eq g) i) ∈ A.ambient := by
  apply A.clip_mem
  intro j hj
  by_cases h : i = j
  · subst j
    have he := A.letter_sign g i hj
    have heq : A.fiber i ∩ A.fiber i = A.fiber i := Finset.inter_self _
    exact (congrArg Perm.sign (show mask g.val.outer (A.fiber i ∩ A.fiber i) _
        = mask g.val.outer (A.fiber i) _ by
      ext x
      by_cases hx : x ∈ A.fiber i
      · rw [mask_in _ (heq.symm ▸ hx),mask_in _ hx]
      · rw [mask_out _ (fun hy => hx (Finset.mem_inter.mp hy).1),mask_out _ hx])).trans he
  · rw [mask_eq_one _ _,map_one]
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
    exact False.elim (h (((A.mem_fiber _ _).mp h₁).symm.trans ((A.mem_fiber _ _).mp h₂)))

def piece (g : A.ambient) (i : ι) : A.ambient := ⟨_,A.full_clip g i⟩

theorem piece_supported {g : A.ambient} (hg : g ∈ A.batch B) (i : ι) :
    A.piece g i ∈ A.batch (B ∩ A.fiber i) := by
  apply (within_iff _ _ _).mpr
  intro x hx
  by_cases he : x ∈ A.fiber i
  · have h := (within_iff _ _ _).mp hg x (fun h => hx (Finset.mem_inter.mpr ⟨h,he⟩))
    have hm := clip_in (A.stable_fiber (A.color_eq g) i) he
    exact ⟨hm.1.trans h.1,hm.2.trans h.2⟩
  · exact clip_out _ he

theorem tail_piece (g : A.ambient) (i : ι) :
    (g * (A.piece g i)⁻¹).val =
      clip g.val (A.fiber i)ᶜ (A.stable_fiber (A.color_eq g) i).compl := by
  apply mul_right_cancel (b := (A.piece g i).val)
  rw [Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]
  exact (clip_product (A.stable_fiber (A.color_eq g) i)).symm

def LocalOnly (g : A.ambient) : Prop :=
  ∀ x, A.letter (A.color x) → g.val.outer x = x

theorem batch_le (L : Subgroup A.ambient)
    (hl : ∀ g ∈ A.batch B, A.LocalOnly g → g ∈ L)
    (ha : ∀ i, A.letter i → A.batch (B ∩ A.fiber i) ≤ L) : A.batch B ≤ L := by
  have h (s : Finset ι) (g : A.ambient) (hg : g ∈ A.batch B)
      (hs : ∀ x, A.letter (A.color x) → A.color x ∉ s → g.val.outer x = x) : g ∈ L := by
    induction s using Finset.induction_on generalizing g with
    | empty => exact hl g hg (fun x hx => hs x hx (Finset.notMem_empty _))
    | @insert i s _ ih =>
      by_cases hi : A.letter i
      · have hp := A.piece_supported hg i
        have hm := A.batch_mono Finset.inter_subset_left hp
        have hm' := ha i hi hp
        have hq : g * (A.piece g i)⁻¹ ∈ L := by
          apply ih _ ((A.batch B).mul_mem hg ((A.batch B).inv_mem hm))
          intro x hx hn
          rw [A.tail_piece]
          by_cases he : A.color x = i
          · exact (clip_out _ (by simpa using he : x ∉ (A.fiber i)ᶜ)).1
          · have hx' : x ∈ (A.fiber i)ᶜ := Finset.mem_compl.mpr (by simpa using he)
            exact (clip_in _ hx').1.trans (hs x hx (by simp [he,hn]))
        exact (inv_mul_cancel_right g (A.piece g i)) ▸ L.mul_mem hq hm'
      · apply ih g hg
        intro x hx hn
        exact hs x hx (by simp [hn,show A.color x ≠ i from fun he => hi (he ▸ hx)])
  intro g hg
  exact h (Finset.univ.image A.color) g hg fun x _ hx =>
    False.elim (hx (Finset.mem_image_of_mem A.color (Finset.mem_univ x)))

end GI.Position.Batches.Mixed.Layout
