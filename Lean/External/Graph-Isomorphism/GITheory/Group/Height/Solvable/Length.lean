module

public import GITheory.Group.Height.Solvable.Chief

@[expose] public section

/-!
# A squared-log bound for derived length

Thirty-two contractions more than halve the remaining volume.
Each contraction costs at most one plus its rounded-up binary
logarithm in derived length.
-/

namespace GI.Height.Derived

open Subgroup

universe u

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {k i n x : ℕ}

theorem iterate (hv : volume G ≤ 2^k) (hi : 26^i * volume G < 27^i) :
    Subgroup.derivedSeries G (i * (k+1)) = ⊥ := by
  induction i generalizing G with
  | zero =>
    simp only [pow_zero,one_mul] at hi
    have : Subsingleton G := by
      by_contra! _
      exact (volume.pos G).not_ge (by omega)
    exact Subsingleton.elim _ _
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply killed _ hv
    apply contracted
    intro K _ _ _ he
    apply ih (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 27)
    rw [mul_left_comm,← pow_succ']
    refine (Nat.mul_le_mul_left _ he).trans_lt ?_
    rwa [← mul_assoc,← pow_succ]

private theorem enough (hk : n ≤ 2^k) :
    26^(32*(k+1)) * n < 27^(32*(k+1)) := by
  rw [pow_mul,pow_mul]
  have hh : 26^32 * 2 ≤ 27^32 := by decide
  have he := Nat.pow_le_pow_left hh (k+1)
  rw [mul_pow] at he
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (hk.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))) (by positivity)) he

theorem length (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (hv : volume G ≤ 2^k) :
    Subgroup.derivedSeries G (32 * (k+1)^2) = ⊥ := by
  rw [pow_two,← mul_assoc]
  exact iterate hv (enough hv)

private theorem quartic (hk : 64 ≤ k) : 4 * (2*k+5)^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.pow_le_pow_left
      (show 7*(2*(k+1)+5) ≤ 8*(2*k+5) by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2]
    omega

theorem square (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (hx : 2^64 ≤ x) (hv : volume G ≤ 4*x^2) :
    ∃ e, Subgroup.derivedSeries G e = ⊥ ∧ e^2 ≤ 256*x := by
  let k := Nat.log 2 x
  have hk : 64 ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have hl := (quartic hk).trans (Nat.pow_log_le_self 2 (by omega : x ≠ 0))
  have hn : volume G ≤ 2^(2*k+4) := by
    have h := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le 2
    refine hv.trans ((Nat.mul_le_mul_left _ h).trans ?_)
    rw [← pow_mul,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  refine ⟨_,length G hn,?_⟩
  rw [mul_pow,← pow_mul]
  change 32^2 * (2*k+5)^4 ≤ 256*x
  omega

end GI.Height.Derived
