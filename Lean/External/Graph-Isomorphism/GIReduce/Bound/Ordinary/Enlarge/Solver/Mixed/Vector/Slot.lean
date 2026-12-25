module

public import GIReduce.Bound.Ordinary.Elementary.Quota
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.State

@[expose] public section

/-!
# Charging an elementary piece to composition mass

The piece is the kernel between the old and the new images
of one factor. This kernel is abelian. Its prime-power order
therefore pays for its dimension even when an alternating
factor elsewhere in the group has discounted mass.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer GI.Height
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group) (i : Fin F.m)

theorem scalar_round (p : ℕ) (hp : 1 < p) : Nat.clog 2 p ≤ 2 * Nat.log 2 p := by
  have h := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ p from hp)
  omega

theorem next_comm : IsMulCommutative (next F B U hb i).ker := by
  constructor
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  exact setLike_mul_comm ((mem_next F B U hb i _).mp x.property)
    ((mem_next F B U hb i _).mp y.property)

theorem piece_mass :
    Module.finrank (ZMod (B.characteristic U)) (piece F B U hb i) *
      Nat.log 2 (B.characteristic U) ≤ mass (F.Part i) := by
  let _ := next_comm F B U hb i
  have h : Nat.card (next F B U hb i).ker =
      (B.characteristic U) ^ Module.finrank (ZMod (B.characteristic U)) (piece F B U hb i) := by
    rw [← Nat.card_congr (pieceEquiv F B U hb i),
      Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod]
  rw [← mass.abelian_prime_power v.prime h]
  exact (mass.normal (next F B U hb i).ker).trans
    (mass.image _ ((Frame.lower B hb).subgroupMap_surjective (F.Part i)))

theorem piece_bits :
    Module.finrank (ZMod (B.characteristic U)) (piece F B U hb i) *
      Nat.clog 2 (B.characteristic U) ≤ 2 * mass (F.Part i) := by
  apply (Nat.mul_le_mul_left _ (scalar_round _ v.prime.one_lt)).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (piece_mass F B U hb i)

end GI.Faithful.Ordinary.Elementary.Slots
