module

public import GITheory.LogSquared.Positions.RankRules
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# A common integer invariant for the number and degrees of simple quotients
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

/-- The square in the second bound reserves half the exponent for the
largest minimum index. The factor w will be a constant times the field bits. -/
structure Profile {I : Type} [Fintype I] (T : I → Type) [∀ i, Group (T i)]
    (d c w : ℕ) : Prop where
  count : 2 ^ Fintype.card I ≤ d ^ c
  degree : ∀ i, 2 ^ Fintype.card I * (Nat.clog 2 (Simple.minIndex (T i)))^(2*c) ≤
    (d*w)^(2*c)

namespace Profile
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    {m s d b c w : ℕ}

theorem mono (h : Profile T d c w) (hd : d ≤ m) : Profile T m c w :=
  ⟨h.count.trans (Nat.pow_le_pow_left hd _),fun i =>
    (h.degree i).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hd) _)⟩

theorem small_square {a : ℕ} (hd : 0 < d) (hw : 12 ≤ w)
    (hb : Nat.clog 2 b ≤ w) (ha : a ≤ max b (d^2)) :
    Nat.clog 2 a ^ 2 ≤ d * w^2 := by
  rcases le_max_iff.mp ha with h|h
  · exact (Nat.pow_le_pow_left ((Nat.clog_mono_right 2 h).trans hb) _).trans
      (Nat.le_mul_of_pos_left _ hd)
  have hl : Nat.clog 2 a ≤ Nat.clog 2 d * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hp : 2 ^ Nat.clog 2 d ≤ 2 * d := by
    rcases eq_or_lt_of_le (show 1 ≤ d from hd) with e|h'
    · subst d; simp
    exact Binary.pow_clog_le h'
  have ht := Binary.polynomial_le (Nat.clog 2 d) 2
  apply (Nat.pow_le_pow_left hl 2).trans
  rw [mul_pow]
  apply le_trans _ (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hw 2))
  have he := (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans ht
  omega

theorem small (hd : 0 < d) (hw : 12 ≤ w) (hb : Nat.clog 2 b ≤ w)
    (h : 2 ^ Fintype.card I ≤ d ^ c) (i : I) (hi : Simple.minIndex (T i) ≤ max b (d^2)) :
    2 ^ Fintype.card I * Nat.clog 2 (Simple.minIndex (T i)) ^ (2*c) ≤ (d*w)^(2*c) := by
  rw [pow_mul,pow_mul (d*w)]
  apply (Nat.mul_le_mul h (Nat.pow_le_pow_left (small_square hd hw hb hi) c)).trans
  rw [← mul_pow]
  exact le_of_eq (by rw [mul_pow d w,← mul_assoc,sq d])

end Profile

end GI.LogSquared.Positions
end

