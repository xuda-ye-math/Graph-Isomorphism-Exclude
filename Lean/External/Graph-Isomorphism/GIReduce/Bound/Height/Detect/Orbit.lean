module

public import GITheory.Table.Fixed.Alternating.BoundedOrbit
public import GITheory.Table.Fixed.Alternating.Action

@[expose] public section

/-!
# Certifying alternating type by a bounded orbit

A simple perfect group of order v!/2 with a nontrivial orbit of
size at most v embeds in the alternating group on v letters. This
makes the recognition test sound even when the reconstruction
of putative letters was run on a group of unknown type.
-/

namespace GI.Height.Compute.Detect

open Sift Tables.Fixed.Recognition Equiv Function Subgroup

variable {G Y : Type} [Group G] {v : ℕ}

theorem alternating_of_embedding [Finite G] [Group.IsPerfect G]
    (hv : 5 ≤ v) (he : 2 * Nat.card G = v.factorial) (h : EmbedsSym v G) :
    Nonempty (G ≃* alternatingGroup (Fin v)) := by
  obtain ⟨f,hf⟩ := h
  let u := Perm.sign.comp f
  have ht : (commutator G).map u = ⊥ := by
    rw [map_commutator_eq,commutator_eq_bot_iff_le_centralizer]
    exact fun _ _ => mem_centralizer_iff.mpr (fun _ _ => mul_comm _ _)
  rw [Group.IsPerfect.commutator_eq_top,Subgroup.map_top] at ht
  have ha : f.range ≤ alternatingGroup (Fin v) := by
    rintro _ ⟨x,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (mem_bot.mp (ht.le ⟨x,rfl⟩))
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have heq : f.range = alternatingGroup (Fin v) := by
    apply Subgroup.eq_of_le_of_card_ge ha
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin,
      ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv,he]
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr heq)⟩

variable [DecidableEq Y] (ρ : RightAction G Y) (y : Y) (s : List G) (hs : listGroup s = ⊤)

def smallOrbit (v : ℕ) :=
  match bounded ρ y s v v with
  | none => false
  | some l => decide (1 < l.length)

include hs in
theorem orbit_index [Finite G] [Finite Y] (h : smallOrbit ρ y s v) :
    1 < (ρ.stabilizer y).index ∧ (ρ.stabilizer y).index ≤ v := by
  let := Fintype.ofFinite Y
  unfold smallOrbit at h
  split at h
  · contradiction
  rename_i l hl
  obtain ⟨hu,rfl⟩ := (bounded_some _ _ _ _).mp hl
  have hi : (ρ.stabilizer y).index = (stages ρ y s v).length := by
    have he := stabilizer_order ρ y s
    rw [hs,Subgroup.card_top,top_inf_eq] at he
    apply Nat.eq_of_mul_eq_mul_left (n := Nat.card (ρ.stabilizer y)) Nat.card_pos
    rw [length_full _ _ _ _ hu,← he,mul_comm,index_mul_card]
  rw [hi]
  exact ⟨of_decide_eq_true h,hu⟩

include hs in
theorem orbit_sound [Finite G] [Finite Y] [IsSimpleGroup G] [Group.IsPerfect G]
    (hv : 5 ≤ v) (he : 2 * Nat.card G = v.factorial) (h : smallOrbit ρ y s v) :
    Nonempty (G ≃* alternatingGroup (Fin v)) := by
  obtain ⟨hl,hu⟩ := orbit_index ρ y s hs h
  exact alternating_of_embedding hv he
    (embedsSym_of_index _ (mt index_eq_one.mpr hl.ne') hu)

include hs in
theorem orbit_accept {g : G} (hg : ρ.act y g ≠ y) (f : Fin v → Y)
    (hcover : ∀ a : G, ∃ i, f i = ρ.act y a) : smallOrbit ρ y s v := by
  have h : ∀ a ∈ listGroup s, ∃ i, f i = ρ.act y a := fun a _ => hcover a
  have hn : Nat.card (Fin v) ≤ v := (Nat.card_fin _).le
  have hl := (reached_bound ρ y s f h v).trans hn
  rw [reached_card] at hl
  have he : bounded ρ y s v v = some (stages ρ y s v) :=
    (bounded_some _ _ _ _).mpr ⟨hl,rfl⟩
  have hu : 1 < (reached ρ y s v).card := by
    apply Finset.one_lt_card.mpr
    exact ⟨ρ.act y g,reached_complete ρ y s f h _ hn (hs.ge (mem_top _)),y,
      (mem_reached ρ y s).mpr ⟨1,stages_one _ _ _ _,ρ.act_one _⟩,hg⟩
  rw [reached_card] at hu
  simp only [smallOrbit,he,decide_eq_true_eq,hu]

end GI.Height.Compute.Detect

