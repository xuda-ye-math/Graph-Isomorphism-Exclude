module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Normalizer

@[expose] public section

/-!
# Opposite signs

If a representative moves U off itself, it carries every positive
root to a negative root. Compatibility with negation then determines
its action on the two sets of roots.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws)
  (sep : D.Separated) (n : D.N)

include h

theorem sign_reversing (rev : ∀ j, D.pos j → ¬ D.pos (D.σ n j)) :
    conjSub n.val D.U = D.opposite := by
  have hf : ∀ j, ¬ D.pos (D.σ n j) → D.pos j := by
    intro j hj
    by_contra he
    apply rev _ ((h.sign j).mpr he)
    rwa [h.perm_neg,h.sign]
  simp only [U,conjSub_iSup,h.action]
  refine le_antisymm ?_ ?_
  · exact iSup_le fun j => iSup_le fun hj => D.X_le_opposite (rev j hj)
  refine iSup_le fun j => iSup_le fun hj => ?_
  obtain ⟨k,rfl⟩ := (D.σ n).surjective j
  exact le_iSup_of_le k (le_iSup_of_le (hf k hj) le_rfl)

include sep

theorem representative_opposite (hd : Disjoint (conjSub n.val D.U) D.U) :
    conjSub n.val D.U = D.opposite := by
  apply D.sign_reversing h n
  intro j hj
  apply D.negative_of_disjoint sep
  rw [← h.action]
  exact hd.mono_left (conjSub_mono _ (D.X_le_U hj))

theorem normalizer_opposite_of_rep (cells : D.Cells)
    (hn : conjSub n.val D.U = D.opposite) : normalizer D.opposite = D.opposite ⊔ D.H := by
  rw [← hn,← conjSub_normalizer,D.normalizer_U_of_cells h sep cells,B,conjSub_sup,
    conjSub_eq_self (D.N_normalizes_H h n.property)]

theorem opposite_coords (cells : D.Cells) (g : G) (hd : Disjoint (conjSub g D.U) D.U) :
    Disjoint D.opposite D.U ∧ normalizer D.opposite = D.opposite ⊔ D.H ∧
      ∃ u ∈ D.U, conjSub g D.U = conjSub u D.opposite := by
  obtain ⟨u,hu,n,he⟩ := D.conjugate_coords cells g
  have hw : Disjoint (conjSub n.val D.U) D.U := by
    apply (disjoint_conjSub u).mp
    rwa [← he,conjSub_eq_self (D.U.le_normalizer hu)]
  have hn := D.representative_opposite h sep n hw
  rw [hn] at he hw
  exact ⟨hw,D.normalizer_opposite_of_rep h sep n cells hn,u,hu,he⟩

end GI.Geck.Bruhat.Datum
