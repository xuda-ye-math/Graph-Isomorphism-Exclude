module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table

@[expose] public section

/-!
# A common quartic monomial for the homogeneous ledger

The roster allowance fits under the local request cap. Only this cap
contributes a power of the work scale. The coordinate and coefficient
terms are paid directly from the input size.
-/

namespace GI.Vector.Affine.Frame.Coordinate

open GI.Bound GI.Bound.CurrentTop GI.Quartic Chart.Action

variable {d m k n ℓ : ℕ}

theorem roster_le (m ℓ k : ℕ) : rosterBound m ℓ ≤ LocalModel.budget m ℓ k := by
  have hc : 0 < LocalModel.coefficient :=
    Nat.mul_pos (Nat.add_pos_right _ (by decide)) (by decide)
  have h : Nat.log 2 m + ℓ ≤ LocalModel.coefficient * (Nat.log 2 m + ℓ ^ 3) :=
    (Nat.add_le_add_left (Nat.le_self_pow (by decide : 3 ≠ 0) ℓ) _).trans
      (Nat.le_mul_of_pos_left _ hc)
  have hr : rosterBound m ℓ ≤ 2 ^ (Nat.log 2 m + ℓ) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  exact (hr.trans (Nat.pow_le_pow_right (by decide) h)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

def localPrice : Monomial :=
  let c := LocalModel.coefficient
  let test : Monomial := ⟨c * (64 * 20282 ^ 3), 2 * c⟩
  (test.plus ⟨0,8⟩).plus ⟨0,90⟩

private theorem convert {a b : ℕ} (hw : m ≤ n ^ 2) :
    workScale d ^ a * m ^ b ≤ (Monomial.mk a (2*b)).eval (workScale d) n := by
  rw [Monomial.eval,Nat.pow_mul n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)

private theorem field_size (hn : 2 ≤ n) (hk : k ≤ n^2) :
    (k+1)^30 ≤ (Monomial.mk 0 90).eval (workScale d) n := by
  have h : 1 ≤ n^2 := Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le hn)
  have he : k+1 ≤ n^3 := by
    rw [Nat.pow_succ]
    exact (Nat.add_le_add hk h).trans ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hn))
  rw [Monomial.eval,pow_zero,one_mul,show 90 = 3 * 30 from rfl,pow_mul]
  exact Nat.pow_le_pow_left he _

theorem localBudget_le (hd : 5 ≤ d) (hm : 0 < m) (hn : 2 ≤ n) (hw : m ≤ n^2) (hk : k ≤ n^2) :
    localBudget m (20282 * eta d) k ≤ localPrice.eval (workScale d) n := by
  rw [localBudget,max_eq_right (roster_le _ _ _)]
  apply le_trans (LocalModel.budget_le hd hm (k := k) (c := 20282) le_rfl)
  unfold localPrice
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  apply Nat.add_le_add _ (field_size hn hk)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hn)
  apply Nat.add_le_add (convert hw)
  rw [Monomial.eval,pow_zero,one_mul,show 8 = 2 * 4 from rfl,pow_mul]
  exact Nat.pow_le_pow_left hw _

end GI.Vector.Affine.Frame.Coordinate
