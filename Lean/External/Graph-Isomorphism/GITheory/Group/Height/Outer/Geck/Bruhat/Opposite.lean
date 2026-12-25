module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Signs

@[expose] public section

/-!
# Uniqueness of the torus-stable opposite

First the torus centralizes the intersection of U with the normalizer
of the opposite. A trivial fixed group makes this intersection trivial.
A translation taking the opposite to another torus-stable group must
then itself be fixed.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws)
  (sep : D.Separated)
  (abelian : ∀ a ∈ D.H, ∀ b ∈ D.H, a*b = b*a)
  (fixed : ∀ x ∈ D.U, (∀ t ∈ D.H, t*x = x*t) → x = 1)

include h abelian fixed

theorem disjoint_normalizer (hd : Disjoint D.opposite D.U)
    (hn : normalizer (D.opposite : Set G) = D.opposite ⊔ D.H) :
    Disjoint (normalizer (D.opposite : Set G)) D.U := by
  apply disjoint_def.mpr
  intro x hx hu
  apply fixed x hu
  intro t ht
  have hk := D.U.mul_mem (le_normalizer_iff.mp (D.H_normalizes_U h) t ht x hu)
    (D.U.inv_mem hu)
  have hw : t*x*t⁻¹*x⁻¹ ∈ D.opposite := by
    change x ∈ ((normalizer (D.opposite : Set G) : Subgroup G) : Set G) at hx
    rw [hn,coe_mul_of_right_le_normalizer_left _ _ (D.H_normalizes_opposite h)] at hx
    obtain ⟨w,hw,a,ha,rfl⟩ := hx
    have he : t*(w*a)*t⁻¹*(w*a)⁻¹ = t*w*t⁻¹*w⁻¹ := by
      simp only [mul_inv_rev,mul_assoc]
      rw [← mul_assoc a t⁻¹,abelian _ ha _ (D.H.inv_mem ht),mul_assoc, mul_inv_cancel_left]
    rw [he]
    exact D.opposite.mul_mem (le_normalizer_iff.mp (D.H_normalizes_opposite h) _ ht _ hw)
      (D.opposite.inv_mem hw)
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (disjoint_def.mp hd hw hk))

theorem trivial_translation (hd : Disjoint D.opposite D.U)
    (hn : normalizer (D.opposite : Set G) = D.opposite ⊔ D.H)
    {u : G} (hu : u ∈ D.U) (hs : D.H ≤ normalizer (conjSub u D.opposite)) : u = 1 := by
  rw [← conjSub_normalizer] at hs
  apply fixed u hu
  intro t ht
  have h₁ := (normalizer (D.opposite : Set G)).mul_mem (mem_conjSub.mp (hs ht))
    ((normalizer (D.opposite : Set G)).inv_mem (D.H_normalizes_opposite h ht))
  have h₂ := D.U.mul_mem (D.U.inv_mem hu)
    (le_normalizer_iff.mp (D.H_normalizes_U h) _ ht _ hu)
  rw [← mul_assoc,← mul_assoc] at h₂
  have he := mul_inv_eq_one.mp (disjoint_def.mp (D.disjoint_normalizer h abelian fixed hd hn) h₁ h₂)
  rw [mul_assoc] at he
  exact inv_mul_eq_iff_eq_mul.mp he

include sep

theorem unique_opposite_of_cells (cells : D.Cells) (g : G)
    (hd : Disjoint (conjSub g D.U) D.U) (hs : D.H ≤ normalizer (conjSub g D.U)) :
    conjSub g D.U = D.opposite := by
  obtain ⟨hd,hn,u,hu,he⟩ := D.opposite_coords h sep cells g hd
  rw [he] at hs ⊢
  rw [D.trivial_translation h abelian fixed hd hn hu hs,conjSub_one]

theorem unique_opposite (gen : D.Generated) (g : G)
    (hd : Disjoint (conjSub g D.U) D.U) (hs : D.H ≤ normalizer (conjSub g D.U)) :
    conjSub g D.U = D.opposite :=
  D.unique_opposite_of_cells h sep abelian fixed (D.cells h gen) g hd hs

end GI.Geck.Bruhat.Datum
