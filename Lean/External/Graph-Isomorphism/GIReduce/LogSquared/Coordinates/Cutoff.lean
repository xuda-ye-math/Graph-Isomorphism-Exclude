module

public import GITheory.Vector.Source.Atoms.Branch

@[expose] public section

/-!
# Fixing the large unions at the logarithmic cutoff
-/

namespace GI.LogSquared.Coordinates

namespace Cutoff

def slots (m : ℕ) := max 64 (129 * Nat.clog 2 (m+2))
def threshold (m : ℕ) := Nat.clog 2 (slots m + 2)

variable {m l s : ℕ}

theorem card (hc : 2 ^ l ≤ m) : l ≤ Nat.clog 2 (m+2) :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((hc.trans (Nat.le_add_right _ _)).trans (Nat.le_pow_clog (by decide) _))

theorem capacity (hc : 2 ^ l ≤ m) (hs : 2 ^ s ≤ m ^ 128) :
    l + s ≤ slots m := by
  have h := hs.trans (Nat.pow_le_pow_left ((Nat.le_add_right m 2).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)) 128)
  rw [← pow_mul] at h
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact le_trans (by have := card hc; omega : l+s ≤ 129 * Nat.clog 2 (m+2)) (le_max_right _ _)

theorem fee (hc : 2 ^ l ≤ m) (hs : 2 ^ s ≤ m ^ 128)
    (hb : l * threshold m ≤ s + 2*l) :
    l.factorial * 2^(70*l) ≤ m ^ 200 := by
  have hh : l ≤ 2 ^ threshold m :=
    ((capacity hc (s := 0) (by
      have hp : 0 < m := (Nat.pow_pos (by decide : 0 < 2)).trans_le hc
      exact Nat.one_le_pow _ _ hp)).trans
        (Nat.le_add_right (slots m) 2)).trans (Nat.le_pow_clog (by decide) _)
  have hf := (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left hh l)
  rw [← pow_mul,mul_comm (threshold m)] at hf
  refine (Nat.mul_le_mul_right (2^(70*l)) hf).trans ?_
  rw [← pow_add]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : l * threshold m + 70*l ≤ s + l*72)).trans ?_
  rw [pow_add,pow_mul,show 200 = 128+72 by rfl,pow_add m]
  exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc 72)

theorem budget (hc : 2 ^ l ≤ m) (hs : 2 ^ s ≤ m ^ 128) :
    2^(s+2*l) ≤ m^130 := by
  rw [pow_add,mul_comm 2 l,pow_mul,show 130 = 128+2 by rfl,pow_add m]
  exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc 2)

end Cutoff

end GI.LogSquared.Coordinates

