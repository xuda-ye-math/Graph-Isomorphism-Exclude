module

public import GITheory.Group.Suzuki.Action.Translation
public import GITheory.Group.Wilson.Action.Long.RankOne
public import GITheory.Group.Wilson.Action.Opposite
public import GITheory.Group.Wilson.Action.Suzuki.RankOne
public import GITheory.Group.Wilson.Action.Torus.Basic

@[expose] public section

/-!
# Recovering the generators from four root groups

The two rank-one calculations supply different one-parameter tori.
Combining their parameters gives the entire split torus. For the
short root, having all first parameters suffices because squaring
realizes every central parameter.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem le_of_simple_roots (hτ : Twist τ) {K : Subgroup (Ambient F)}
    (h0 : ambientX hτ 0 ≤ K) (h7 : ambientX hτ 7 ≤ K)
    (h8 : ambientX hτ 8 ≤ K) (h15 : ambientX hτ 15 ≤ K) :
    group τ ≤ K := by
  have hs : ShortCell.pair hτ ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a,b,rfl⟩ | ⟨a,b,rfl⟩)
    · exact h0 ⟨a,b,rootElt_short hτ a b⟩
    rw [rho_swift]
    exact h8 ⟨a,b,rfl⟩
  have hl : Subgroup.closure {g : Ambient F | (∃ u, g = long τ u) ∨
      ∃ u, g = sigma F * long τ u * (sigma F)⁻¹} ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨u,rfl⟩ | ⟨u,rfl⟩)
    · exact h7 ⟨u,0,rootElt_long hτ u 0⟩
    rw [sigma_long]
    exact h15 ⟨u,0,rfl⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ (rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩)
  · exact hs (rho_generate hτ)
  · exact hl (sigma_generate hτ)
  · exact h0 ⟨1,1,(rootElt_short hτ 1 1).trans (swift_one hτ)⟩
  · exact h7 ⟨1,0,rootElt_long hτ 1 0⟩
  have ht := K.mul_mem (hl (long_diagonal_generate hτ a))
    (hs (short_torus_generate hτ (a*b)))
  rwa [torus_mul,mul_one,inv_mul_cancel_left] at ht

theorem swift_mem_of_first (hτ : Twist τ) {K : Subgroup (Ambient F)}
    (h : ∀ a, ∃ b, swift hτ a b ∈ K) (a b : F) : swift hτ a b ∈ K := by
  have hz (t : F) : swift hτ 0 t ∈ K := by
    obtain ⟨x,rfl⟩ := Suzuki.weight_surjective hτ t
    obtain ⟨y,hy⟩ := h x
    have hx := K.pow_mem hy 2
    rwa [sq,swift_mul,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add] at hx
  obtain ⟨y,hy⟩ := h a
  have ht := K.mul_mem hy (hz (b-y))
  rwa [swift_mul,map_zero,mul_zero,add_zero,add_zero,add_comm y,sub_add_cancel] at ht

end GI.Wilson
