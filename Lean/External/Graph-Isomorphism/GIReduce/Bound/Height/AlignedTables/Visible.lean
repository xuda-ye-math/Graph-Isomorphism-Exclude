module

public import GIReduce.Bound.Height.AlignedTables.Actual

@[expose] public section

/-!
# Detecting elements by their action on point stabilizers

In a supported alternating group, a moved letter and its image
have distinct stabilizers. This test can be transported along a
surjective reading, without finding the simple factors of its kernel.
-/

namespace GI.Height.Alignment

open Equiv Subgroup

variable {A B X : Type} [Group A] [Group B] {ρ : A →* Equiv.Perm X} {W : Subgroup A}

def Visible (ρ : A →* Equiv.Perm X) (W : Subgroup A) : Prop :=
  ∀ w : W, w ≠ 1 → ∃ (u : W) (p : X),
    ρ u.val p = p ∧ ρ u.val (ρ w.val p) ≠ ρ w.val p

theorem Visible.pullback {V : Subgroup B} (h : Visible ρ W)
    (f : B →* A) (hf : Function.Injective f) (hm : V.map f = W) :
    Visible (ρ.comp f) V := by
  intro w hw
  let z : W := ⟨f w.val,hm ▸ mem_map_of_mem _ w.property⟩
  have hz : z ≠ 1 := fun he => hw (Subtype.ext
    (hf ((congrArg Subtype.val he).trans (map_one f).symm)))
  obtain ⟨u,p,hu,hp⟩ := h z hz
  obtain ⟨v,hv,he⟩ := hm.ge u.property
  refine ⟨⟨v,hv⟩,p,?_,?_⟩
  · change ρ (f v) p = p
    rw [he,hu]
  change ρ (f v) (ρ z.val p) ≠ ρ z.val p
  rw [he]
  exact hp

theorem Visible.bottom (f : A →* Equiv.Perm X) : Visible f ⊥ :=
  fun w hw => (hw (Subtype.ext (mem_bot.mp w.property))).elim

theorem Visible.congr {σ : A →* Equiv.Perm X} (h : Visible ρ W)
    (he : ∀ w : W, ρ w.val = σ w.val) : Visible σ W := by
  intro w hw
  obtain ⟨u,p,hu,hp⟩ := h w hw
  exact ⟨u,p,by rw [← he,hu],by rw [← he,← he]; exact hp⟩

theorem separate_letters {t : ℕ} {s : Finset (Fin t)} (hs : 4 ≤ s.card)
    {x y : Fin t} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∃ g ∈ GI.Alternating.onLetters s, g.val x = x ∧ g.val y ≠ y := by
  have hh : 1 < ((s.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hh
  obtain ⟨hay,ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hby,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hax,ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbx,hb⟩ := Finset.mem_erase.mp hb
  have hg := Perm.isThreeCycle_swap_mul_swap_same hay.symm hby.symm hab
  refine ⟨⟨_,hg.mem_alternatingGroup⟩,GI.Alternating.mem_onLetters.mpr ?_,?_,?_⟩
  · change (swap y a * swap y b).support ⊆ s
    rw [swap_comm y a,Perm.support_swap_mul_swap (by simp [hay,hab,hby.symm])]
    simp [Finset.insert_subset_iff,ha,hb,hy]
  · simp [swap_apply_def,hne,hax.symm,hbx.symm]
  · simp [swap_apply_def,hby,hab.symm]

theorem visible_at {t : ℕ} (w : W) (f : W →* alternatingGroup (Fin t)) (hw : f w ≠ 1)
    {s : Finset (Fin t)} (hs : 4 ≤ s.card) (hr : f.range = GI.Alternating.onLetters s)
    (hm : ∀ a : Fin t, ∃ p : X, ∀ u : W, ρ u.val p = p ↔ (f u).val a = a) :
    ∃ (u : W) (p : X), ρ u.val p = p ∧ ρ u.val (ρ w.val p) ≠ ρ w.val p := by
  obtain ⟨x,hx⟩ : ∃ x, (f w).val x ≠ x := by
    by_contra! h
    exact hw (Subtype.ext (Equiv.ext h))
  have hl : (f w).val.support ⊆ s :=
    GI.Alternating.mem_onLetters.mp (hr.le ⟨w,rfl⟩)
  obtain ⟨v,hv,hx',hy'⟩ := separate_letters (y := (f w).val x) hs (hl (Perm.mem_support.mpr hx))
    (hl (Perm.mem_support.mpr (fun he => hx ((f w).val.injective he)))) hx.symm
  obtain ⟨u,rfl⟩ := hr.ge hv
  obtain ⟨p,hp⟩ := hm x
  refine ⟨u,p,(hp u).mpr hx',fun he => hy' ?_⟩
  have hz : ρ (w⁻¹*u*w).val p = p := by
    rw [coe_mul,coe_mul,coe_inv,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,he]
    exact (ρ w.val).symm_apply_apply p
  have hy := (hp _).mp hz
  rw [map_mul,map_mul,map_inv,coe_mul,coe_mul,coe_inv,Perm.mul_apply,Perm.mul_apply] at hy
  exact (f w).val.symm.injective (hy.trans ((f w).val.symm_apply_apply x).symm)

end GI.Height.Alignment
