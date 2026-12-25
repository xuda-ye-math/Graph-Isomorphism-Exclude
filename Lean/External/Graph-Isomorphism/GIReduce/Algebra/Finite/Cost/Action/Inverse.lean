module

public import GIReduce.Algebra.Finite.Cost.Action.Units
public import GIReduce.Algebra.Finite.Smooth

@[expose] public section

/-!
# Recovering an inverse from a forward generator matrix

A permutation of degree d has order dividing d factorial.
For its image M, compute M^(d! - 1) by binary powering. The
exponent fits into d² bits, including the case d = 0.
-/

namespace GI.FiniteAlgebra.ActionProgram.Arithmetic

open Duplex

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

def power (M : Square F n) (k : ℕ) : Plan F (Square F n) :=
  if h : k = 0 then .done 1
  else
    (power M (k/2)).bind fun Y =>
    (times Y Y).bind fun Z =>
      if k%2 = 0 then .done Z else times Z M
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem power_spec (M : Square F n) {k w : ℕ} (hk : k < 2^w) :
    Uses service (power M k) (M^k) (w*productUnits n) := by
  induction w generalizing k with
  | zero =>
    rw [pow_zero] at hk
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk),power,dite_eq_left rfl,pow_zero]
    exact Uses.ret _ _ _
  | succ w ih =>
    rw [power]
    split
    next h =>
      rw [h,pow_zero]
      exact Uses.ret _ _ _
    next h =>
      rw [pow_succ] at hk
      rw [Nat.succ_mul]
      refine (ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hk)).bind ?_
      refine (times_spec _ _).bind ?_
      split
      next he =>
        have eq : k/2+k/2 = k := by omega
        rw [← pow_add,eq]
        exact Uses.ret _ _ _
      next he =>
        have eq : k/2+k/2+1 = k := by omega
        exact (times_spec _ _).replace (by rw [← pow_add,← pow_succ,eq])

def invert (d : ℕ) (M : Square F n) := power M (d.factorial-1)

theorem invert_spec (d : ℕ) (M : Square F n) :
    Uses service (invert d M) (M^(d.factorial-1)) (d*d*productUnits n) :=
  power_spec M ((Nat.sub_lt (Nat.factorial_pos _) (by decide : 0 < 1)).trans_le
    (Transport.factorial_bound _))

def prepare (d : ℕ) (M : Square F n) (h : M^d.factorial = 1) :
    Query (Exact F) (Square F n)ˣ :=
  (Witness.checked _ (invert_spec d M)).bind fun Z =>
    .done ⟨Z.val, M,
      by rw [Z.property,← pow_succ,Nat.sub_add_cancel (Nat.factorial_pos d),h],
      by rw [Z.property,← pow_succ',Nat.sub_add_cancel (Nat.factorial_pos d),h]⟩

theorem prepare_spec (d : ℕ) (M : Square F n) (h : M^d.factorial = 1)
    (u : (Square F n)ˣ) (hu : u.inv = M) :
    Uses (runExact F) (prepare d M h) u (d*d*productUnits n) := by
  refine (Witness.checked_spec (invert_spec d M)).bind (b := 0) ?_
  refine (Uses.ret _ _ _).replace ?_
  apply inv_injective
  exact Units.ext hu.symm

end GI.FiniteAlgebra.ActionProgram.Arithmetic
