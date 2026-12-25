module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Cells

@[expose] public section

/-!
# The normalizer of the positive group

A representative normalizing U cannot take a positive root to a
negative one. The decomposition then forces the normalizer to be B.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws) (sep : D.Separated)

include sep in
theorem positive_of_le {i : ι} (hx : D.X i ≤ D.U) : D.pos i := by
  by_contra he
  exact sep.1 i (disjoint_self.mp ((sep.2 i he).mono_right hx))

include sep in
theorem negative_of_disjoint {i : ι} (hx : Disjoint (D.X i) D.U) : ¬ D.pos i :=
  fun hi => sep.1 i (disjoint_self.mp (hx.mono_right (D.X_le_U hi)))

theorem conjugate_coords (cells : D.Cells) (g : G) :
    ∃ u ∈ D.U, ∃ n : D.N, conjSub g D.U = conjSub u (conjSub n.val D.U) := by
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := cells g
  exact ⟨u,hu,⟨n,hn⟩,by rw [conjSub_mul,conjSub_mul,conjSub_eq_self (D.U.le_normalizer hv)]⟩

include h sep

theorem representative_normalizes (n : D.N) :
    n.val ∈ normalizer D.U ↔ n.val ∈ D.H := by
  refine ⟨fun hn => h.stabilizer n ?_,fun hx => D.H_normalizes_U h hx⟩
  intro i hi
  apply D.positive_of_le sep
  rw [← h.action]
  exact (conjSub_mono _ (D.X_le_U hi)).trans (conjSub_eq_self hn).le

theorem normalizer_U_of_cells (cells : D.Cells) : normalizer D.U = D.B := by
  refine le_antisymm ?_ (D.B_normalizes_U h)
  intro g hg
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := cells g
  have h₁ := mul_mem hg (inv_mem (D.U.le_normalizer hv))
  rw [mul_inv_cancel_right] at h₁
  have h₂ := mul_mem (inv_mem (D.U.le_normalizer hu)) h₁
  rw [inv_mul_cancel_left] at h₂
  have ht : n ∈ D.H := (D.representative_normalizes h sep ⟨n,hn⟩).mp h₂
  exact D.B.mul_mem (D.B.mul_mem (mem_sup_left hu) (mem_sup_right ht)) (mem_sup_left hv)

theorem normalizer_U (gen : D.Generated) : normalizer D.U = D.B :=
  D.normalizer_U_of_cells h sep (D.cells h gen)

end GI.Geck.Bruhat.Datum
