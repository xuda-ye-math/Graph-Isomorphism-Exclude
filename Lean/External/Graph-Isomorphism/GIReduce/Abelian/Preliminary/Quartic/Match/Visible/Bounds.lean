module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Count

@[expose] public section

/-!
# Common budgets for the actual board

Each simple projection uses its displayed alphabet. The count of
projections can be charged either to the order of the coordinate
group or to a faithful module. The latter charge is valid for every
module giving the stated admissibility bound.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Simple GI.Abelian.Preliminary Subgroup Function

variable {G X K : Type} [Group G] [Fintype X] [Group K]
    (F : Board G X) {π : G →* K} {E : Subgroup K}
    (onto : Surjective π) (hA : F.A = π.ker) (hW : F.W = E.comap π)

    {d a : ℕ} (hg : GammaHat d K) (ord : ExceptionalOrder.{0} d a)

include onto hA hW hg ord in
theorem points_size :
    F.points.length ≤ Nat.card F.Index * (Scales.mk d).P ^ (33 + a) := by
  rw [← F.mark_card,Mark,Nat.card_sigma,Nat.card_eq_fintype_card,← (show (Finset.univ : Finset F.Index).card = _ from Finset.card_univ),
    ← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  change Nat.card (Fin (F.alphabet i).points.length) ≤ _
  rw [Nat.card_fin]
  simpa only [sparseExponent,Nat.mul_zero,Nat.add_zero] using
    (F.alphabet i).size ord (F.atom_embeds onto hA hW hg i)

variable [DecidableEq X] [DecidableEq G] [Finite K] [E.Normal] (ha : Accept E)

include onto hA hW ha in
theorem counts :
    Nat.card F.Index ≤ Nat.clog 2 (Nat.card K) ∧
    ∀ v, Admissible K v → 2 * Nat.card F.Index ≤ v := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup K)
  have : Group.IsSolvable (QuotientGroup.mk' c.intersection).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  obtain ⟨T,g,fin,simple,perfect,I,fi,ne,⟨e⟩⟩ :=
    ha.power (QuotientGroup.mk'_surjective c.intersection) (radical_free c)
  have h := F.count onto hA hW e
  exact ⟨h.trans (Marks.count e),fun _ had =>
    (Nat.mul_le_mul_left 2 h).trans (had.quotient_power e)⟩

include onto hA hW ha hg ord

theorem points_log :
    F.points.length ≤ Nat.clog 2 (Nat.card K) * (Scales.mk d).P ^ (33 + a) :=
  (F.points_size onto hA hW hg ord).trans
    (Nat.mul_le_mul_right _ (F.counts onto hA hW ha).1)

theorem points_admissible {v : ℕ} (had : Admissible K v) :
    2 * F.points.length ≤ v * (Scales.mk d).P ^ (33 + a) := by
  apply (Nat.mul_le_mul_left 2 (F.points_size onto hA hW hg ord)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((F.counts onto hA hW ha).2 _ had)

end GI.Abelian.Heavy.Compute.Central.Board

