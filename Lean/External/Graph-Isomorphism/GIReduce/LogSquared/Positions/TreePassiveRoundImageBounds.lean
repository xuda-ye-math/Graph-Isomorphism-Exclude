module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageDomain

@[expose] public section

/-!
# Polynomial presentation sizes in the same allowance used for the image tables
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
theorem pair_exponent {k : ℕ} (hk : 1 ≤ k) : 64*(k+1) ≤ (64*k+1)*2 := by omega

theorem domain_allowance {W d t : ℕ} (hw : 32 ≤ W) (hd : d^2 ≤ W) (ha : t ≤ W^3) :
    2*d+t ≤ W^4 ∧ (d^2+1)*t+d^2+d^2 ≤ W^5 := by
  have hx : d ≤ W := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hd
  have h3 : W ≤ W^3 := Nat.le_self_pow (by decide) _
  constructor
  · calc
      _ ≤ 3 * W^3 := by omega
      _ ≤ W * W^3 := Nat.mul_le_mul_right _ (by omega)
      _ = W^4 := by ring
  calc
    _ ≤ (W + 1) * W^3 + W + W :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hd 1) ha) hd) hd
    _ ≤ (W + 3) * W^3 := by nlinarith
    _ ≤ (W^2) * W^3 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = W^5 := by ring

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

local notation "pairs" => imagePair π D s hs tabs hp models kernel
local notation "axes" => imageAxes π D s hs tabs hp models kernel
local notation "red₁" => reduceAxes π depthX
local notation "prod₁" => imageProduct π D s hs tabs hp models kernel
local notation "links" => axisLinks π D s hs tabs hp models kernel
local notation "defect" => defectList π D s hs tabs
local notation "rad₁" => radLinks π D s hs tabs
local notation "rows₁" => joinRows Finset.univ.toList links rad₁

variable [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)]
    {W : ℕ} (hd : Fintype.card X^2 ≤ W) (ht : ∀ i, imageFuel tabs i k ≤ W)

include hd ht in
theorem paired_volume (hk : 1 ≤ k) :
    (∑ i, Nat.card (pairs i).position) ≤ W^3 := by
  have h (i : I) : Nat.card (pairs i).position ≤ W^2 := by
    have bound := ht i
    rw [imageFuel,(tabs i).length] at bound
    apply ((pairs i).orderBound (imagePair_bound π D s hs tabs hp models kernel i)).trans
    refine le_trans ?_ (Nat.pow_le_pow_left bound 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.card_pos (pair_exponent hk)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [show 3 = 2+1 by rfl,pow_succ W 2,mul_comm (W^2)]
  exact he.trans (Nat.mul_le_mul_right _ ((image_count π D hp).trans hd))

include hd ht in
theorem comparison_sizes (hk : 1 ≤ k) (hw : 32 ≤ W) :
    (comparisonDomain π D s hs tabs hp models kernel).points.length ≤ W^4 ∧
    (imageRows π D s hs tabs hp models kernel).length ≤ W^5 := by
  have ha := paired_volume π D s hs tabs hp models kernel hd ht hk
  have h := domain_allowance hw hd ha
  rw [comparisonDomain_size]
  exact ⟨h.1,(imageRows_size π D s hs tabs hp models kernel).trans h.2⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

