module

public import GIReduce.Vector.Selection.Transfer
public import GITheory.Vector.Selection.Quota

@[expose] public section

/-!
# Orbit charge for a selected class

The inequalities hold for each target batch separately. In particular,
different recursive calls may lift to different subgroups. A short
class has no entropy charge, even when the ambient degree is large.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X L Y : Type} [Group G] [Group L] {ρ : RightAction G X}
    {σ : RightAction L Y} {d D : ℕ}

theorem fixed_volume {E : Finset Y} {U : Subgroup L} (h : Stable σ U E) :
    volume (action σ) U E = 1 := by
  have he : images (action σ) U E = {E} := by
    ext H
    rw [mem_images,Set.mem_singleton_iff]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact h g hg
    · rintro rfl
      exact ⟨1,U.one_mem,(action σ).act_one _⟩
  rw [volume,he,Nat.card_unique]

def debit (d b n : ℕ) := if b ≤ n then Site.quota d b else 1

namespace Track

variable [DecidableEq X] (T : Track ρ σ) (A : Family ρ d D) (E : Finset Y) (b : ℕ)

theorem charge [Finite G] (hb : 0 < b) (he : Stable σ ⊤ E) {H B : Finset Y}
    (ht : H ∈ images (action σ) ⊤ (T.seed A E b)) (hi : H ⊆ B)
    (U : Subgroup L) (hs : Stable σ U B) :
    volume (action σ) ⊤ (T.seed A E b) * A.potential (T.lift U) ≤
      (D+1) * (debit d b E.card * 2^B.card) * A.potential T.group := by
  rcases le_or_gt b E.card with hu|hu
  · have h := A.charge (T.lift_le U) (T.stable E he) (T.seed_realizes A E b hb hu)
      (T.tracked _ ht) (Finset.map_subset_map.mpr hi) (T.lift_stable B U hs)
    rw [T.size,Finset.card_map] at h
    rw [debit,ite_eq_left hu]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ D)))
  · rw [T.seed_small A E b hu,fixed_volume he,one_mul,debit,ite_eq_right (not_le.mpr hu),one_mul]
    exact (budget_mono d T.group (T.lift U) A.sites (T.lift_le U)).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))))

end Track
end GI.Selection
