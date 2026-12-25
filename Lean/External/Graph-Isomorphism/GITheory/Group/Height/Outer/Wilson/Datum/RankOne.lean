module

public import GITheory.Group.Height.Outer.Wilson.Datum.Basic
public import GITheory.Group.Wilson.Action.Reflect
public import GITheory.Group.Wilson.Action.Long.Generate
public import GITheory.Group.Wilson.Action.Long.RankOne
public import GITheory.Group.Wilson.Action.Suzuki.RankOne

@[expose] public section

/-!
# The two rank-one relations and generation

The explicit matrix factorizations at indices zero and seven lift
to the generated group. Their opposite roots have indices eight
and fifteen.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F} (hτ : Twist τ)

theorem X_short_rank_one (x : group τ) (hx : x ∈ X hτ 8) (hne : x ≠ 1) :
    ∃ a ∈ X hτ 0, ∃ h ∈ H τ, ∃ b ∈ X hτ 0, x = a * reflectR τ * h * b := by
  obtain ⟨u,v,hx⟩ := (mem_X hτ 8 x).mp hx
  have he : rho F * swift hτ u v * (rho F)⁻¹ = x.val := by
    rw [← rootElt_short hτ u v,rho_rootElt]
    exact hx
  have hu : swift hτ u v ≠ 1 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← he,h,mul_one,mul_inv_cancel]
    rfl
  obtain ⟨a,b,c,d,e,f,h⟩ := short_rank_one hτ u v hu
  refine ⟨_,elem_mem hτ 0 a b,_,torus_mem_H τ e f,_,elem_mem hτ 0 c d,Subtype.ext ?_⟩
  change x.val = rootElt hτ 0 a b * rho F * torus τ e f * rootElt hτ 0 c d
  rw [← he,rootElt_short,rootElt_short,h]

theorem X_long_rank_one (x : group τ) (hx : x ∈ X hτ 15) (hne : x ≠ 1) :
    ∃ a ∈ X hτ 7, ∃ h ∈ H τ, ∃ b ∈ X hτ 7, x = a * reflectS τ * h * b := by
  obtain ⟨u,v,hx⟩ := (mem_X hτ 15 x).mp hx
  have he : sigma F * long τ u * (sigma F)⁻¹ = x.val := by
    rw [← rootElt_long hτ u v,sigma_rootElt]
    exact hx
  have hu : u ≠ 0 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← he,h,long_zero,mul_one,mul_inv_cancel]
    rfl
  obtain ⟨a,b,c,d,h⟩ := long_rank_one hτ u hu
  refine ⟨_,elem_mem hτ 7 a 0,_,torus_mem_H τ c d,_,elem_mem hτ 7 b 0,Subtype.ext ?_⟩
  change x.val = rootElt hτ 7 a 0 * sigma F * torus τ c d * rootElt hτ 7 b 0
  rw [← he,rootElt_long,rootElt_long,h]

theorem datum_rank_one (i : (datum hτ).simple) (x : group τ)
    (hx : x ∈ (datum hτ).X ((datum hτ).neg i)) (hne : x ≠ 1) :
    ∃ a ∈ (datum hτ).X i, ∃ h ∈ (datum hτ).H, ∃ b ∈ (datum hτ).X i,
      x = a * ((datum hτ).rep i).val * h * b := by
  change x ∈ X hτ (i.val + 8) at hx
  rcases datum_simple hτ i with hi | hi
  · rw [datum_rep_zero hτ i hi,hi]
    rw [hi] at hx
    exact X_short_rank_one hτ x hx hne
  rw [datum_rep_seven hτ i hi,hi]
  rw [hi] at hx
  exact X_long_rank_one hτ x hx hne

theorem datum_generated : (datum hτ).Generated := by
  unfold Geck.Bruhat.Datum.Generated
  apply top_unique
  rw [← simple_generate hτ]
  have h₀ : (0 : Fin 16) ∈ (datum hτ).simple := by simp [datum]
  have h₇ : (7 : Fin 16) ∈ (datum hτ).simple := by simp [datum]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact fun _ hx => Subgroup.subset_closure ⟨⟨0,h₀⟩,Or.inl hx⟩
  · exact fun _ hx => Subgroup.subset_closure ⟨⟨7,h₇⟩,Or.inl hx⟩
  · exact fun _ hx => Subgroup.subset_closure ⟨⟨0,h₀⟩,Or.inr hx⟩
  · exact fun _ hx => Subgroup.subset_closure ⟨⟨7,h₇⟩,Or.inr hx⟩

end GI.Wilson
