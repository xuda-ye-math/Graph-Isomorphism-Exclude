module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedBridge

@[expose] public section

/-!
# Sum enumeration operations over the actual quotient axes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {B I X : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [Fintype X] [DecidableEq X] [DecidableEq B]
    (π : B →* ∀ i, T i) (D : Domain B X) (s : List B) (hs : listGroup s = ⊤)
    (tabs : ∀ i, CoverTable (T i))

local notation "depthX" => Fintype.card X^2
attribute [local instance] jointDefect_normal

variable [Finite B] [∀ i, Group.IsPerfect (T i)] (hp : Surjective π)
    {p k : ℕ} {w : I → ℕ} (models : ∀ i, NaturalCover (T i) p (w i))
    (kernel : ∀ i, Nat.card (imageRead π (Fintype.card X^2) i).ker ≤
      Nat.card (models i).field ^ ((models i).dimension*k))
open GI.Faithful.Enumeration

omit [DecidableEq X] [DecidableEq B] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [∀ i, Group.IsPerfect (T i)] in
include hp D in
theorem image_count [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)] :
    Fintype.card I ≤ depthX := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ ((Nat.card_le_card_of_surjective π hp).trans (degree_depth D))
  rw [Nat.card_pi]
  simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => (2 : ℕ))
    (g := fun i => Nat.card (T i)) fun i _ => Finite.one_lt_card

include kernel hp in
theorem image_total [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)]
    {W : ℕ} (hw : 32 ≤ W) (hd : depthX ≤ W) (ht : ∀ i, imageFuel tabs i k ≤ W) :
    (∑ i, imageCharge π D s hs tabs k i) ≤ W^10 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    image_work π D s hs tabs hp models kernel hw hd i (ht i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  apply he.trans
  rw [show 10 = 9+1 by rfl,pow_succ W 9,mul_comm (W^9)]
  exact Nat.mul_le_mul_right _ ((image_count π D hp).trans hd)

end Passive

end Mixed
end GI.LogSquared.Positions
end

