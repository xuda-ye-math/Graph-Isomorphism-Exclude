module

public import GIModel.Enumeration
public import GITheory.Bound.Quartic.Scale
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Local enumeration and the exact ordered orbit

The local cost uses the logarithm of the factorial only once. A successful
bounded search does not depend on the allowance used to certify it. In
particular, changing that allowance preserves the order of every returned
representative and each Schreier generator.
-/

namespace GI.Enumeration.Local

open GI.Bound.CurrentTop

theorem factorial_le_work (d : ℕ) : d.factorial ≤ workScale d := by
  rw [workScale, degreeExponent, Nat.mul_comm d, Nat.pow_mul]
  exact (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left
    ((Nat.le_add_right d 2).trans (Nat.le_pow_clog (by decide) _)) _)

theorem eta_le_exponent {d : ℕ} (hd : 2 ≤ d) : eta d ≤ degreeExponent d := by
  have hp : 0 < Nat.clog 2 (d + 2) := Nat.clog_pos (by decide) (by omega)
  exact max_le (hd.trans (Nat.le_mul_of_pos_right _ hp))
    (Nat.clog_le_of_le_pow (factorial_le_work d))

theorem classified_cap {d k : ℕ} (hd : 2 ≤ d) :
    2 ^ (k * eta d) ≤ workScale d ^ k := by
  rw [workScale, ← Nat.pow_mul, Nat.mul_comm k]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (eta_le_exponent hd))

end GI.Enumeration.Local

namespace GI.Tables.Bounded

variable {G X : Type*} [Group G] [DecidableEq X] {ρ : RightAction G X} {x : X}
    {s l r a : List G} {c d f g : ℕ}

theorem search_unique (h : search ρ x s c f a = some l)
    (k : search ρ x s d g a = some r) : l = r := by
  induction f generalizing g a with
  | zero => contradiction
  | succ f ih =>
    cases g with
    | zero => contradiction
    | succ g =>
      rw [search] at h k
      by_cases ht : (expandOnce ρ x s a).length ≤ a.length
      · rw [ite_eq_left ht] at h k
        exact Option.some.inj (h.symm.trans k)
      rw [ite_eq_right ht] at h k
      split at h
      · split at k
        · exact ih h k
        · contradiction
      · contradiction

theorem representatives_unique (h : representatives ρ x s c = some l)
    (k : representatives ρ x s d = some r) : l = r :=
  search_unique h k

end GI.Tables.Bounded
