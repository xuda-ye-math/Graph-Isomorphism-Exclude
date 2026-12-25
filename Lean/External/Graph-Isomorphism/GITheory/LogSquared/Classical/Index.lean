module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Index accounting for a descent through natural stabilizers

All costs in this file are subgroup indices. They do not measure
the bit cost of constructing a stabilizer. A paid step includes
both the possible entry to a parabolic and the restriction inside it.
-/

namespace GI.LogSquared.Classical

variable {q p j h w c : ℕ}

theorem entry (hq : 2 ≤ q) (hj : 2 ≤ j) :
    q^(j+1)-1 ≤ (q^j-1)^2 := by
  have hb : 2*q ≤ q^j := calc
    _ ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hj
  obtain ⟨t,ht⟩ : ∃ t, q^j = t+1 := ⟨q^j-1,by omega⟩
  rw [pow_succ,ht,Nat.add_sub_cancel]
  apply Nat.sub_le_of_le_add
  nlinarith [Nat.mul_le_mul_right (t+1) (show 2*q ≤ t+1 by omega)]

theorem paid (hq : 2 ≤ q) (hj : 2 ≤ j) (hd : q^j*w ≤ p*h) :
    ((q^(j+1)-1)*(p*(q^j-1))) * w^3 ≤ p^4*h^3 := by
  calc
    _ ≤ ((q^j)^2*(p*q^j)) * w^3 := by
      have ht : q^j-1 ≤ q^j := Nat.sub_le _ _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        ((entry hq hj).trans (Nat.pow_le_pow_left ht 2)) (Nat.mul_le_mul_left _ ht))
    _ = p*(q^j*w)^3 := by ring
    _ ≤ p*(p*h)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)
    _ = _ := by ring

inductive Route (p q : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop {j h c : ℕ} (pos : 0 < h) (last : c ≤ q^3) : Route p q j h c
  | free {j h c : ℕ} (tail : Route p q j h c) : Route p q (j+1) h c
  | step {j h w c i : ℕ} (large : 2 ≤ j) (drop : q^j*w ≤ p*h)
      (index : i ≤ (q^(j+1)-1)*(p*(q^j-1)))
      (tail : Route p q j w c) : Route p q (j+1) h (i*c)

theorem Route.bound (hp : 1 ≤ p) (hq : 2 ≤ q) (r : Route p q j h c) :
    c ≤ p^(4*j)*q^3*h^3 := by
  induction r with
  | @stop j h c pos last =>
    exact last.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)))
  | free _ ih =>
    exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hp (by omega))))
  | @step j h w c i large drop index _ ih =>
    calc
      _ ≤ i*(p^(4*j)*q^3*w^3) := Nat.mul_le_mul_left i ih
      _ = p^(4*j)*q^3*(i*w^3) := by ring
      _ ≤ p^(4*j)*q^3*(p^4*h^3) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ index).trans (paid hq large drop))
      _ = _ := by rw [Nat.mul_add,mul_one,pow_add]; ring

/-- Only the initial nontrivial action needs to be exhibited to absorb
the field size and the dimension of the natural representation. -/
theorem Route.polynomial (hp : 1 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ q)
    (hj : 2 ≤ j) (hw : 0 < w) (hd : q^j*w ≤ p*h) (r : Route p q (j+1) h c) :
    c ≤ h^18 := by
  have hm : q^j ≤ q*h :=
    ((Nat.le_mul_of_pos_right _ hw).trans hd).trans (Nat.mul_le_mul_right h hpq)
  have hqh : q ≤ h := by
    have hi : q*q ≤ q*h := by
      rw [← sq]
      exact (Nat.pow_le_pow_right (show 0 < q by omega) hj).trans hm
    exact le_of_mul_le_mul_left hi (by omega)
  have hn : p^(j+1) ≤ h^3 := calc
    _ ≤ q^(j+1) := Nat.pow_le_pow_left hpq _
    _ = q^j*q := pow_succ _ _
    _ ≤ h*h*h := Nat.mul_le_mul (hm.trans (Nat.mul_le_mul_right _ hqh)) hqh
    _ = _ := by ring
  calc
    _ ≤ p^(4*(j+1))*q^3*h^3 := r.bound hp hq
    _ = (p^(j+1))^4*q^3*h^3 := by rw [Nat.mul_comm 4,pow_mul]
    _ ≤ (h^3)^4*h^3*h^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hqh _))
    _ = _ := by ring

end GI.LogSquared.Classical
