module

public import GITheory.Vector.Recursion.Tree
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A visit bound for all three auxiliary request families

The weight charges the positive dimension over the initial field. Its
constant factor pays for the exact node and its terminating restriction
chain. A probe family and a proper continuation each spend at most a
quarter of the available weight. They can therefore be siblings, even
when the enclosing problem resumes at its original dimension.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

structure Size (C : ℕ) where
  s : ℕ
  M : ℕ
  mass : ℕ
  forest : ℕ
  positive : 0 < M
  height : mass ≤ 256 * s
  retained : forest ≤ C * s

namespace Size

variable {C : ℕ} (c : ℕ) (x y : Size C)

def power := 16 * (c + 2) + 1

def reserve (C : ℕ) := 514 + C + c + c * power c

def rate (C : ℕ) := 4 * reserve c C

def exponent := rate c C * x.s + 2 * x.mass + x.forest

def weight := 4 * 2 ^ x.exponent c * x.M ^ power c

theorem positive_weight : 0 < x.weight c :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.pow_pos x.positive)

theorem chain : 4 * x.M ≤ x.weight c := by
  have hm : x.M ≤ x.M ^ power c := by
    simpa only [pow_one] using Nat.pow_le_pow_right x.positive
      (show 1 ≤ power c by unfold power; omega)
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hm

theorem cap : x.weight c ≤ 2 ^ (2 + (rate c C + 512 + C) * x.s) * x.M ^ power c := by
  apply Nat.mul_le_mul_right
  change 2^2 * 2 ^ x.exponent c ≤ _
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [exponent, Nat.add_mul, Nat.add_mul]
  have := x.height
  have := x.retained
  omega

structure Inherited (x y : Size C) : Prop where
  same : y.s = x.s
  sub : y.mass ≤ x.mass
  cut : y.forest ≤ x.forest

theorem inherit_exp (h : x.Inherited y) : y.exponent c ≤ x.exponent c := by
  rw [exponent, exponent, h.same]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.sub) _) h.cut

theorem contract (h : x.Inherited y) (hd : y.M < x.M) : y.weight c < x.weight c := by
  apply Nat.mul_lt_mul_of_le_of_lt
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (x.inherit_exp c y h))
  · exact Nat.pow_lt_pow_left hd (by unfold power; omega)
  · exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem split {k : ℕ} (hs : y.s = x.s) (hd : y.M ≤ x.M) (hm : y.mass < x.mass)
    (hf : k * 2 ^ y.forest ≤ 2 ^ x.forest) :
    4 * k * y.weight c ≤ x.weight c := by
  have hb : 4 * k * 2 ^ y.exponent c ≤ 2 ^ x.exponent c := by
    rw [exponent, exponent, hs, pow_add _ _ y.forest, pow_add _ _ x.forest]
    calc
      _ = 2 ^ (2 + (rate c C * x.s + 2 * y.mass)) * (k * 2 ^ y.forest) := by
        rw [pow_add 2 2]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hf
  unfold weight
  rw [← Nat.mul_assoc, Nat.mul_left_comm (4 * k)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb) (Nat.pow_le_pow_left hd _)

theorem continuation (h : x.Inherited y) (hd : y.M ≤ x.M) (hm : y.mass < x.mass) :
    4 * y.weight c ≤ x.weight c := by
  simpa only [Nat.mul_one] using x.split c y (k := 1) h.same hd hm
    (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) h.cut)

theorem same {b k : ℕ} (h : x.Inherited y) (hb : 2 ≤ b) (hk : k ≤ b ^ c)
    (hd : b * y.M ^ 16 ≤ x.M ^ 16) : 4 * k * y.weight c ≤ x.weight c := by
  have hb' : 4 * k ≤ b ^ (c + 2) := by
    rw [pow_add, Nat.mul_comm 4]
    exact Nat.mul_le_mul hk (Nat.pow_le_pow_left hb 2)
  have hm : y.M ≤ x.M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < b)).trans hd
  have hw : 4 * k * y.M ^ power c ≤ x.M ^ power c := by
    rw [power, pow_succ, pow_succ, pow_mul, pow_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hb').trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hd _)) hm
  unfold weight
  rw [Nat.mul_left_comm (4 * k)]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (x.inherit_exp c y h))) hw

theorem fresh_exp (hs : 4 * y.s ≤ 3 * x.s) (hp : 0 < x.s) :
    2 + c * x.s + y.exponent c + c * x.s * power c ≤ x.exponent c := by
  have hy : y.s ≤ x.s := by omega
  have hm := y.height.trans (Nat.mul_le_mul_left 256 hy)
  have hf := y.retained.trans (Nat.mul_le_mul_left C hy)
  have hr := Nat.mul_le_mul_left (reserve c C) hs
  have hv : rate c C * y.s + reserve c C * x.s ≤ rate c C * x.s := by
    unfold rate
    rw [Nat.mul_assoc, Nat.mul_assoc]
    nlinarith only [hr]
  unfold exponent
  rw [reserve, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm c] at hv
  omega

theorem fresh {k : ℕ} (hs : 4 * y.s ≤ 3 * x.s) (hp : 0 < x.s)
    (hk : k ≤ 2 ^ (c * x.s)) (hd : y.M ≤ 2 ^ (c * x.s) * x.M) :
    4 * k * y.weight c ≤ x.weight c := by
  unfold weight
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))).trans ?_
  rw [mul_pow, ← pow_mul]
  calc
    _ = 4 * 2 ^ (2 + c * x.s + y.exponent c + c * x.s * power c) * x.M ^ power c := by
      rw [pow_add, pow_add, pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (x.fresh_exp c y hs hp)))

theorem bounded_family (xs : List ℕ) (h : ∀ n ∈ xs, 4 * xs.length * n ≤ x.weight c) :
    4 * xs.sum ≤ x.weight c := by
  rw [← List.map_id xs, ← List.sum_map_mul_left]
  apply GI.Selection.Tree.share
  intro a ha
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
  rw [List.length_map, ← Nat.mul_assoc, Nat.mul_comm xs.length]
  exact h n hn

theorem siblings {probes tail localVisits : ℕ}
    (hp : 4 * probes ≤ x.weight c) (hc : 4 * tail ≤ x.weight c)
    (hl : localVisits ≤ x.M + 1) : localVisits + probes + tail ≤ x.weight c := by
  have := x.positive
  have := x.chain c
  omega

end Size
end GI.Auxiliary.SingleExponential.Recursion
