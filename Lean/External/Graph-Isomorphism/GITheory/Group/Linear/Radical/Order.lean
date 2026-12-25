module

public import GITheory.Group.Linear.Radical.Summand

@[expose] public section

/-!
# Polynomial order of solvable normal subgroups

In a finite irreducible linear group, every solvable normal subgroup
has order at most the thirteenth power of the module size. A disjoint
simple summand contributes only its irreducible image order. No
estimate on outer automorphisms is needed.
-/

namespace GI.Linear.Radical

open Subgroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} (R : Subgroup H)

def Good (U : Submodule K V) : Prop :=
  ∃ h : Stable R U, (h.restrict ()).ker.index ≤ Nat.card U ^ 13

variable {R} {U W : Submodule K V}

theorem fixes (h : Stable R U) (g : R) :
    g ∈ (h.restrict ()).ker ↔ ∀ x ∈ U, g.val.val x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro he x hx
    have h' := h.restrict_apply (Finset.mem_univ ()) g ⟨x,hx⟩
    rw [he] at h'
    exact h'.symm
  intro he
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact (h.restrict_apply (Finset.mem_univ ()) g x).trans (he _ x.property)

variable [Finite K] [Finite V]

omit [Finite K] in
theorem good_bot (R : Subgroup H) : Good R ⊥ := by
  have h : Stable R ⊥ := by
    intro _ _ _ x hx
    rw [show x = 0 from hx,map_zero]
    exact Submodule.zero_mem _
  have he : (h.restrict ()).ker = ⊤ := by
    apply top_unique
    intro g _
    exact (fixes h g).mpr fun x hx => by rw [show x = 0 from hx,map_zero]
  exact ⟨h,by rw [he,index_top]; exact Nat.one_le_pow _ _ Nat.card_pos⟩

omit [Finite K] in
theorem good_sup (hw : Good R W) (hu : Good R U) (hd : Disjoint W U) : Good R (W ⊔ U) := by
  obtain ⟨hw,hw'⟩ := hw
  obtain ⟨hu,hu'⟩ := hu
  have hs := stable_sup hw hu
  have he : (hs.restrict ()).ker = (hw.restrict ()).ker ⊓ (hu.restrict ()).ker := by
    ext g
    rw [mem_inf,fixes,fixes,fixes]
    refine ⟨fun h => ⟨fun _ hx => h _ (Submodule.mem_sup_left hx),
      fun _ hx => h _ (Submodule.mem_sup_right hx)⟩,?_⟩
    intro h x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,h.1 _ hy,h.2 _ hz]
  have hc : Nat.card (W ⊔ U : Submodule K V) = Nat.card W * Nat.card U := by
    have hf := W.finrank_sup_add_finrank_inf_eq U
    rw [hd.eq_bot,finrank_bot,Nat.add_zero] at hf
    rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥(W ⊔ U)),
      Module.natCard_eq_pow_finrank (K := K) (V := W),
      Module.natCard_eq_pow_finrank (K := K) (V := U),hf,pow_add]
  refine ⟨hs,?_⟩
  rw [he,hc,mul_pow]
  exact index_inf_le.trans (Nat.mul_le_mul hw' hu')

theorem good_simple [Group.IsSolvable R] (hm : Minimal (· ∈ irreps R) U) : Good R U := by
  have h := hm.prop.1
  have : Group.IsSolvable (h.restrict ()).range :=
    Group.isSolvable_of_surjective (h.restrict ()).rangeRestrict_surjective
  have he := solvable_irreducible U (h.restrict ()).range (irreducible hm).range
  rw [abelianOrder.of_solvable] at he
  exact ⟨h,by rw [index_ker]; exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans he⟩

theorem order (hi : Irreducible H.subtype) (R : Subgroup H) [R.Normal] [Group.IsSolvable R] :
    Nat.card R ≤ Nat.card V ^ 13 := by
  let s := {W : Submodule K V | Good R W}
  obtain ⟨W,hw⟩ := (Set.toFinite s).exists_maximal ⟨⊥,good_bot R⟩
  have he : W = ⊤ := by
    by_contra hne
    obtain ⟨U,hu,hd⟩ := extend hi hw.prop.choose hne
    have hl : W ⊔ U ≤ W := hw.2 (good_sup hw.prop (good_simple hu) hd) le_sup_left
    exact hu.prop.2 (bot_unique ((le_inf (le_sup_right.trans hl) le_rfl).trans hd.eq_bot.le))
  obtain ⟨h,hb⟩ := (show Good R ⊤ from he ▸ hw.prop)
  have hf : (h.restrict ()).ker = ⊥ := by
    apply bot_unique
    intro g hg
    exact mem_bot.mpr (Subtype.ext (Subtype.ext
      (LinearEquiv.ext fun x => (fixes h g).mp hg x Submodule.mem_top)))
  rw [hf,index_bot,Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).toEquiv] at hb
  exact hb

end GI.Linear.Radical
