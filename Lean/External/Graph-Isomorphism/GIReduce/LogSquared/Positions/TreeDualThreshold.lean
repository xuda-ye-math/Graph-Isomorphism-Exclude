module

public import GIReduce.LogSquared.Positions.TreeDualCutoff

@[expose] public section

/-!
# One large component per simple module and the minimum column count
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {r h : ℕ}

theorem column_power (hb : sectionBits r < r*h) : r^3 ≤ h^4 := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun he => by simp [he] at hb
  have hs : r^7 ≤ (sectionBits r)^4 := Nat.find_spec (seventh_exists r)
  have hx := hs.trans (Nat.pow_le_pow_left hb.le 4)
  rw [show 7 = 4+3 by decide,pow_add,mul_pow] at hx
  exact Nat.le_of_mul_le_mul_left hx (pow_pos hr _)

theorem column_square (hb : sectionBits r < r*h) : r.sqrt*r ≤ h*h := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,sq (r.sqrt),← sq h,← pow_mul]
  exact (Nat.mul_le_mul_right (r^2) (Nat.sqrt_le r)).trans
    (by rw [← pow_succ']; exact column_power hb)

theorem one_component {I F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] [Nontrivial V] {A : I → Type} [∀ i, Group (A i)]
    {s : Finset I} {f : ∀ i, A i →* (V ≃ₗ[F] V)}
    (hs : Family.Simple s f) (hc : Family.Commuting s f) (hw : Nat.card V ≤ 2^r)
    (hl : ∀ i ∈ s, Family.Floor (A i) (2^(sectionBits r)+1))
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ha : f i ≠ 1) (hb : f j ≠ 1) : i = j := by
  have ht : r ≤ sectionBits r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    have hs' : r^7 ≤ (sectionBits r)^4 := Nat.find_spec (seventh_exists r)
    by_cases hr : r = 0
    · simp [hr]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide : 4 ≤ 7)).trans hs'
  have hm := hw.trans (Nat.pow_le_pow_right (by decide) ht)
  by_contra hn
  rcases hs.pair hc hi hj hn with h|h
  · exact (Nat.not_succ_le_self _) (((hl i hi).range _ ha).trans (h.trans hm))
  · exact (Nat.not_succ_le_self _) (((hl j hj).range _ hb).trans (h.trans hm))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

