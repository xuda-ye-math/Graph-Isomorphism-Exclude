module

public import GITheory.Vector.Affine.Normal

@[expose] public section

/-!
# Equivariant complements and fixed vectors modulo a submodule
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {J : Subgroup G} {U : Submodule F V}

theorem Semisimple.complement [Finite V] (h : Semisimple ρ J) (hu : StableOn ρ J U) :
    ∃ T, StableOn ρ J T ∧ U ⊓ T = ⊥ ∧ U ⊔ T = ⊤ := by
  let _ := subspacesFinite F V
  let S := {T : Submodule F V | StableOn ρ J T ∧ U ⊓ T = ⊥}
  have hb : StableOn ρ J ⊥ := by
    intro g _ v hv
    rw [show v = 0 from hv,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨T,⟨ht,he⟩,hm⟩ := (Set.toFinite S).exists_maximal ⟨⊥,hb,inf_bot_eq _⟩
  refine ⟨T,ht,he,h _ ?_⟩
  intro W hw
  by_contra hn
  have hd : W ⊓ (U ⊔ T) = ⊥ :=
    (hw.minimal _ (hw.stable.inf (hu.sup ht)) inf_le_left).resolve_right
      (fun h₁ => hn (h₁.ge.trans inf_le_right))
  have hi : U ⊓ (T ⊔ W) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro x hx
    obtain ⟨t,ht',w,hw',rfl⟩ := Submodule.mem_sup.mp hx.2
    have hz : w = 0 := (Submodule.eq_bot_iff _).mp hd w ⟨hw',
      Submodule.mem_sup.mpr ⟨_,hx.1,-t,T.neg_mem ht',by abel⟩⟩
    subst w
    exact (Submodule.eq_bot_iff _).mp he _ ⟨hx.1,by simpa using ht'⟩
  exact hn (le_sup_right.trans ((hm ⟨ht.sup hw.stable,hi⟩ le_sup_left).trans le_sup_right))

theorem Semisimple.fixed_mod [Finite V] (h : Semisimple ρ J) (hn : NoFixed ρ J)
    (hu : StableOn ρ J U) (v : V) (hv : ∀ g ∈ J, ρ.act g v - v ∈ U) :
    v ∈ U := by
  obtain ⟨T,ht,he,hut⟩ := h.complement hu
  obtain ⟨u,h₁,t,h₂,rfl⟩ := Submodule.mem_sup.mp (hut.ge (show v ∈ (⊤ : Submodule F V) from Submodule.mem_top))
  have hz : t = 0 := by
    apply hn
    intro g hg
    apply sub_eq_zero.mp
    apply (Submodule.eq_bot_iff _).mp he
    refine ⟨?_, T.sub_mem (ht g hg _ h₂) h₂⟩
    have hd := hv g hg
    rw [map_add,add_sub_add_comm] at hd
    exact (U.add_mem_iff_right (U.sub_mem (hu g hg _ h₁) h₁)).mp hd
  simpa only [hz,add_zero] using h₁

end GI.Vector.Affine
