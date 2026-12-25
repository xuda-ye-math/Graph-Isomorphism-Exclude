module

public import GITheory.LogSquared.Positions.RankBudget

@[expose] public section

/-!
# Charging a family by tracing active blocks through a flag
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Incidence
variable {I J : Type} [Fintype J]
    (S : J → Finset I) (F : I → Finset I) (L : I → ℕ)

def Covers : Prop :=
  ∀ j, ∀ i ∈ S j, ∀ x ∈ F i, ∃ r, x ∈ S r ∧ (S j).card ≤ (S r).card

variable (h : Covers S F) (he : ∀ i, ∀ x ∈ F i, L x = L i)
    {d : J → ℕ} {c : ℕ}
    (hb : ∀ j, ∀ i ∈ S j, (S j).card ^ 2 * L i ≤ c * d j)
include h he hb

/-- Each block in the family of i is seen in some row with at least
as many active blocks as j. The sum counts these rows with repetition
only when they have distinct active blocks to pay for it. -/
theorem one (j : J) (i : I) (hi : i ∈ S j) :
    (S j).card * ((F i).card * L i) ≤ c * ∑ r, d r := by
  classical
  let R := Finset.univ.filter fun r => (S j).card ≤ (S r).card ∧ ∃ x ∈ S r, x ∈ F i
  have hu : F i ⊆ R.biUnion S := by
    intro x hx
    obtain ⟨r,hr,hle⟩ := h j i hi x hx
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hle,x,hr,hx⟩,hr⟩
  have hl := (Finset.card_le_card hu).trans Finset.card_biUnion_le
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.subset_univ R))
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨_,hle,x,hx,hF⟩ := Finset.mem_filter.mp hr
  rw [← he i x hF]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hle).trans_eq
    (pow_two _).symm)).trans (hb r x hx)

theorem row (j : J) :
    ∑ i ∈ S j, (F i).card * L i ≤ c * ∑ r, d r := by
  rcases (S j).eq_empty_or_nonempty with h0|hn
  · rw [h0,Finset.sum_empty]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr hn)
  rw [Finset.mul_sum]
  have ha := Finset.sum_le_sum (s := S j) (one S F L h he hb j)
  rwa [Finset.sum_const,smul_eq_mul] at ha

theorem total :
    ∑ j, (∑ i ∈ S j, (F i).card * L i) * d j ≤ c * (∑ r, d r)^2 := by
  rw [pow_two,← mul_assoc,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (row S F L h he hb j)

end Incidence

end GI.LogSquared.Positions
end

