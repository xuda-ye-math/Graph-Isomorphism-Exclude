module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# A regular nilpotent detects the upper triangular flag

A matrix supported strictly above the diagonal with nonzero first
superdiagonal has a nonzero leading entry in each row of each power
before that row vanishes. This proves both the intertwining flag test
and the cyclicity test for the first row.
-/

namespace GI.Ree.Flag

open Matrix

variable {F : Type*} [Field F] {n : ℕ} {A B C : Matrix (Fin n) (Fin n) F}

def Strict (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, j ≤ i → A i j = 0

structure Regular (A : Matrix (Fin n) (Fin n) F) : Prop where
  strict : Strict A
  lead : ∀ i j : Fin n, i.val + 1 = j.val → A i j ≠ 0

theorem Strict.pow (h : Strict A) (k : ℕ) (i j : Fin n) (hl : j.val < i.val + k) :
    (A ^ k) i j = 0 := by
  induction k generalizing j with
  | zero => rw [pow_zero,one_apply_ne (by omega)]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r.val < i.val + k
    · rw [ih r hr,zero_mul]
    rw [h r j (by omega),mul_zero]

theorem Regular.pow (h : Regular A) (k : ℕ) (i j : Fin n) (hl : i.val + k = j.val) :
    (A ^ k) i j ≠ 0 := by
  induction k generalizing j with
  | zero =>
    have he : i = j := by omega
    rw [pow_zero,he,one_apply_eq]
    exact one_ne_zero
  | succ k ih =>
    let r : Fin n := ⟨i.val+k,by omega⟩
    rw [pow_succ,Matrix.mul_apply,Finset.sum_eq_single r]
    · exact mul_ne_zero (ih r rfl) (h.lead r j (by simp [r]; omega))
    · intro t _ ht
      by_cases hs : t.val < i.val + k
      · rw [h.strict.pow k i t hs,zero_mul]
      have he : t.val ≠ i.val + k := fun e => ht (Fin.ext e)
      rw [h.strict t j (by omega),mul_zero]
    simp

theorem Regular.intertwine (h : Regular A) (hb : Strict B) (he : C*A = B*C) :
    C.IsUpperTriangular := by
  have hp (k : ℕ) : C * A^k = B^k * C := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,he,mul_assoc]
  intro i j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    change j < i at hj
    let k := n - i.val
    let l : Fin n := ⟨j.val + k,by unfold k; omega⟩
    have hz : (C * A^k) i l = 0 := by
      rw [hp,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      rw [hb.pow k i r (by unfold k; omega),zero_mul]
    rw [Matrix.mul_apply,Finset.sum_eq_single j] at hz
    · exact (mul_eq_zero.mp hz).resolve_right (h.pow k j l rfl)
    · intro r _ hr
      by_cases ht : r < j
      · rw [ih r ht (ht.trans hj),zero_mul]
      rw [h.strict.pow k r l (by simp [l]; omega),mul_zero]
    simp

theorem Regular.cyclic [NeZero n] (h : Regular A)
    (hf : ∀ k : ℕ, (A^k*C) 0 = (A^k) 0) : C = 1 := by
  have hz (k : ℕ) : (A^k * (C - 1)) 0 = 0 := by
    ext j
    rw [mul_sub,mul_one,Matrix.sub_apply,hf,sub_self]
    rfl
  apply sub_eq_zero.mp
  ext i j
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have he := congrFun (hz i.val) j
    rw [Pi.zero_apply,Matrix.mul_apply,Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_left (h.pow i.val 0 i (by simp))
    · intro r _ hr
      by_cases ht : i < r
      · rw [ih r ht,Matrix.zero_apply,mul_zero]
      rw [h.strict.pow i.val 0 r (by simp; omega),zero_mul]
    simp

theorem alpha_regular (π : F ≃+* F) : Regular (alpha π 1 - 1) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [alpha]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [alpha]

end GI.Ree.Flag
