module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Reflection

@[expose] public section

/-!
# Moving a simple reflection through the positive root group

If n carries the simple root back to a positive root we move the
root element directly across n. In the other case the rank-one
identity changes it to a negative root element first.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws)
include h

theorem conjugate_root (n : D.N) {j : ι} {x : G} (hx : x ∈ D.X j) :
    n.val*x*n.val⁻¹ ∈ D.X (D.σ n j) := by
  rw [← h.action]
  exact conjSub_mem _ hx

theorem inverse_root (n : D.N) {j : ι} {x : G} (hx : x ∈ D.X j) :
    n.val⁻¹*x*n.val ∈ D.X (D.σ n⁻¹ j) := by
  have he := D.conjugate_root h n⁻¹ hx
  rwa [Subgroup.coe_inv,inv_inv] at he

variable (i : D.simple)

theorem flip_inv : D.σ (D.rep i)⁻¹ i = D.neg i := by
  rw [map_inv]
  exact (D.σ (D.rep i)).symm_apply_eq.mpr (D.flip_neg h i).symm

theorem reflect_root {x : G} (hx : x ∈ D.X i) (hne : x ≠ 1) :
    ∃ a ∈ D.X i, ∃ t ∈ D.H, ∃ y ∈ D.X (D.neg i), (D.rep i).val * x = a * t * y := by
  let s := (D.rep i).val
  have hs := D.conjugate_root h (D.rep i) hx
  rw [h.flip] at hs
  have hu : s * x * s⁻¹ ≠ 1 := fun he =>
    hne ((map_eq_one_iff (MulAut.conj s) (MulAut.conj s).injective).mp he)
  obtain ⟨a,ha,t,ht,b,hb,he⟩ := h.rank_one i _ hs hu
  have hy := D.inverse_root h (D.rep i) hb
  rw [D.flip_inv h i] at hy
  refine ⟨a,ha,_,D.rep_torus h i ht,_,hy,?_⟩
  rw [mul_inv_eq_iff_eq_mul.mp he]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem cross (n : D.N) {x : G} (hx : x ∈ D.X i) :
    ∃ a ∈ D.U, ∃ m ∈ D.N, ∃ b ∈ D.U, (D.rep i).val*x*n.val = a*m*b := by
  by_cases hz : x = 1
  · exact ⟨1,one_mem _,_,D.N.mul_mem (D.rep i).property n.property,1,one_mem _,
      by rw [hz,mul_one,one_mul,mul_one]⟩
  by_cases hp : D.pos (D.σ n⁻¹ i)
  · refine ⟨1,one_mem _,_,D.N.mul_mem (D.rep i).property n.property,_,
      D.X_le_U hp (D.inverse_root h n hx),?_⟩
    simp only [one_mul,mul_assoc,mul_inv_cancel_left]
  obtain ⟨a,ha,t,ht,y,hy,he⟩ := D.reflect_root h i hx hz
  have hn : D.pos (D.σ n⁻¹ (D.neg i)) := by rwa [h.perm_neg,h.sign]
  refine ⟨a,D.X_le_U (h.simple_pos i) ha,_,D.N.mul_mem (h.H_le ht) n.property,_,
    D.X_le_U hn (D.inverse_root h n hy),?_⟩
  rw [he]
  simp only [mul_assoc,mul_inv_cancel_left]

end GI.Geck.Bruhat.Datum
