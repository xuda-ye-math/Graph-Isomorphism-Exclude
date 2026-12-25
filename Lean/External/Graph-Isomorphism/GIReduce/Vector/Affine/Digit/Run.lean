module

public import GIReduce.Vector.Affine.Digit.Bill

@[expose] public section

/-!
# Solving the residual vector question

Each successful restart halves the subgroup order. The recursion uses
the square of the original permutation degree as a bound, with one
additional unit to allow a last failed test or a fixed tuple check.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem

variable (T : C.Problem v)

variable {T} {k : ℕ} (E : Short.Engine)

def fixed (h : ∀ g ∈ T.S, N.action.act g v = v) : T.Ledger E k where
  answer := (T.done h).answer
  exact := (T.done h).correct
  tests := 0
  work := 1
  count := Nat.zero_le _
  cost _ _ := by rw [zero_mul,zero_add]

def failed (z : T.Violation) (h : (z.compare E).1 = none) : T.Ledger E (k+1) where
  answer := none
  exact := (T.failure z E h).symm
  tests := 1
  work := z.charge E
  count := Nat.succ_pos _
  cost _ hw := by
    rw [one_mul]
    exact (z.charge_bound E hw).trans (Nat.le_succ _)

def recover (z : T.Violation) (b : GeneratorCoset T.S) (h : (z.compare E).1 = some b)
    (y : (T.next b).Ledger E k) : T.Ledger E (k+1) where
  answer := Dispatch.Result.shift (MonoidHom.id _) b.rep.val y.answer
  exact := by rw [Dispatch.Result.shift_exact,y.exact]; exact T.exact b z E h
  tests := y.tests + 1
  work := y.work + z.charge E
  count := Nat.succ_le_succ y.count
  cost W hw := by
    rw [Nat.succ_mul,add_right_comm]
    exact Nat.add_le_add (y.cost W hw) (z.charge_bound E hw)

def loop (hs : N.action.Simple) (k : ℕ) (T : C.Problem v) (hk : Nat.card T.S < 2^k) :
    T.Ledger E k := by
  cases k with
  | zero => exact False.elim (not_lt_of_ge (Nat.card_pos (α := T.S)) hk)
  | succ k =>
    match T.inspect hs with
    | .fixed h => exact fixed E h
    | .moved z =>
      match h : (z.compare E).1 with
      | none => exact failed E z h
      | some b =>
        have hd : Nat.card (T.next b).S < 2^k := by
          have hs := (T.smaller b z E h).trans_lt hk
          rw [pow_succ] at hs
          omega
        exact recover E z b h (loop hs k (T.next b) hd)

def run (T : C.Problem v) (hs : N.action.Simple) : T.Ledger E (Fintype.card P ^ 2 + 1) :=
  loop E hs _ T (by
    have h := card_le_degree_pow N.π N.faithful
    rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at h
    rw [pow_succ]
    exact T.S.card_le_card_group.trans_lt
      (h.trans_lt (by have := Nat.two_pow_pos (Fintype.card P ^ 2); omega)))

theorem run_cost (T : C.Problem v) (hs : N.action.Simple)
    {W : ℕ} (hw : Short.Rate E (max 1 d * N.dimension) W) :
    (T.run E hs).work ≤ (Fintype.card P ^ 2 + 1) * (localBound d N.dimension + W) + 1 :=
  ((T.run E hs).cost W hw).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (T.run E hs).count))

end Problem
end Restriction
end GI.Vector.Affine.Frame
