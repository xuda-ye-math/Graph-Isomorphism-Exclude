module

public import GIModel.Cost

@[expose] public section

/-!
# I4. Integer guards for faithful calls

A candidate degree is tested only after the trivial and small-domain exits.
A candidate that fails the power comparison is handled by the caller.
-/

namespace GI.Faithful

inductive Route
  | trivial
  | small
  | recurse
  | direct
  deriving DecidableEq, Repr

def route (P s v : ℕ) : Route :=
  if s ≤ 1 then .trivial
  else if s + 2 ≤ P then .small
  else if v ^ 4 ≤ s ^ 3 then .recurse
  else .direct

variable {P s v : ℕ}

theorem recurse_iff :
    route P s v = .recurse ↔ 1 < s ∧ P < s + 2 ∧ v ^ 4 ≤ s ^ 3 := by
  unfold route
  split_ifs <;> simp_all

theorem direct_iff :
    route P s v = .direct ↔ 1 < s ∧ P < s + 2 ∧ s ^ 3 < v ^ 4 := by
  unfold route
  split_ifs <;> simp_all

theorem small_iff :
    route P s v = .small ↔ 1 < s ∧ s + 2 ≤ P := by
  unfold route
  split_ifs <;> simp_all

theorem trivial_iff :
    route P s v = .trivial ↔ s ≤ 1 := by
  unfold route
  split_ifs <;> simp_all

theorem degree_lt (hs : 1 < s) (hv : v ^ 4 ≤ s ^ 3) : v < s := by
  apply Nat.lt_of_not_ge
  intro h
  exact (Nat.pow_lt_pow_right hs (show 3 < 4 by decide)).not_ge
    (le_trans (Nat.pow_le_pow_left h 4) hv)

theorem recursive_lt (h : route P s v = .recurse) : v < s :=
  degree_lt (recurse_iff.mp h).1 (recurse_iff.mp h).2.2

/-- Includes degree zero in the subsequent power accounting. -/
theorem child_power (h : route P s v = .recurse) :
    (max 1 v) ^ 4 ≤ s ^ 3 := by
  obtain ⟨hs, _, hv⟩ := recurse_iff.mp h
  rcases le_total 1 v with h₁ | h₁
  · rwa [max_eq_right h₁]
  · rw [max_eq_left h₁, Nat.one_pow]
    exact Nat.one_le_pow _ _ (by omega)

/-- At a parent with a recursive child, the parameter scale is absorbed
in the arity bound. -/
theorem arity_le {arity a b : ℕ}
    (h : route P s v = .recurse) (ha : arity ≤ P ^ a * (s + 2) ^ b) :
    arity ≤ s ^ (2 * (a + b)) := by
  obtain ⟨hs, hp, _⟩ := recurse_iff.mp h
  have hsq : s + 2 ≤ s ^ 2 := by
    have hmul := Nat.mul_le_mul_left s hs
    rw [Nat.pow_two]
    omega
  calc
    arity ≤ P ^ a * (s + 2) ^ b := ha
    _ ≤ (s + 2) ^ a * (s + 2) ^ b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le a)
    _ = (s + 2) ^ (a + b) := (Nat.pow_add _ _ _).symm
    _ ≤ (s ^ 2) ^ (a + b) := Nat.pow_le_pow_left hsq _
    _ = s ^ (2 * (a + b)) := (Nat.pow_mul _ _ _).symm

end GI.Faithful
