module

public import GITheory.LogSquared.Positions.MixedCharge

@[expose] public section

/-!
# A split movement gap bounds the number and the weight of simple factors
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I J D : Type} [Group G] [Fintype I] (A : Named G I)
    {T : J → Type} [∀ j, Group (T j)] {π : G →* ∀ j, T j}
    {s r : ℕ}

variable [Fintype D] (L : Named G D)
    [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] [Fintype J]
    [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]
    [Finite G] [Group.IsSolvable π.ker]

theorem split_price (main : CFSG) (hp : Surjective π) (h : A.SplitGap L r s)
    (ho : L.Observed s) (hw : ∀ j, Nat.clog 2 (Nat.card (T j)) ≤ r^2) :
    s^2 * (r * Fintype.card J) ≤ s^2 * (countRate * A.linearCost) + countRate * L.linearCost ∧
    s^2 * (r * ∑ j, Nat.clog 2 (Nat.card (T j))) ≤
      s^2 * (orderRate * A.squareCost) + Family.cap*s*r*countRate * L.linearCost := by
  obtain ⟨B,hn,hu,hv⟩ := Movement.mixed π
    (fun j => Classical.choice (families main (T j))) main hp hw
  have hd (j : J) : s^2*r ≤ s^2*A.movement (B j) + L.movement (B j) := by
    rcases h _ (hu.perfect j) (fun he => hn j (he.le.trans bot_le)) with he|he
    · exact (Nat.mul_le_mul_left _ he).trans (Nat.le_add_right _ _)
    rw [mul_comm]
    exact he.trans (Nat.le_add_left _ _)
  have ha := A.totals hu
  constructor
  · refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left _ ha.1) (L.totals hu).1)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => hd j
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
    exact le_trans (le_of_eq (by ring)) ht
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left _ ha.2) (L.light_total ho hv))
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left (Nat.clog 2 (Nat.card (T j)))
    (hd j)).trans (le_of_eq (by ring)))

end Named

end GI.LogSquared.Positions
end

