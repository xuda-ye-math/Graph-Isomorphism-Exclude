module

public import GIReduce.Vector.Homogeneous.Quartic.System.Residual
public import GIReduce.Vector.Homogeneous.Quartic.System.Rates

@[expose] public section

/-!
# Quartic envelopes for the two local tests

The cover degree and coordinate width are bounded by the sixth power
of the input measure. Orbit enumeration introduces one factor of d
factorial before taking a fixed polynomial. The split partition has
its own price in the subsequent selector.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic GI.Bound GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
open GI.Vector.Homogeneous.Split

variable {p d n u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

def scanPrice : Monomial := ⟨256,256⟩

def preparePrice : Monomial := ⟨564,564⟩

def scanCost (xs : List N.G) :=
  Expenses.labels p (Fintype.card P) N.width (xs.map A.denote).length

def prepareCost (s t : List N.G) :=
  let m := Fintype.card P
  A.scanCost s + (Expenses.labels p m N.width (m^2) +
    (Expenses.residual m (Atoms.budget d m) t.length s.length +
      s.length * compressionRate m m))

namespace ExpenseBase

variable (d : ℕ) (hn : 16 ≤ n)

def size : Base :=
  ⟨workScale d * n,hn.trans (Nat.le_mul_of_pos_left n (work_pos d))⟩

theorem measure : n ≤ (size d hn).value := Nat.le_mul_of_pos_left n (work_pos d)

theorem parameter : workScale d ≤ (size d hn).value :=
  Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le hn)

theorem value (k : ℕ) :
    (size d hn).value^k = (Monomial.mk k k).eval (workScale d) n :=
  Nat.mul_pow _ _ _

end ExpenseBase

open ExpenseBase

theorem scan_priced (hd : 5 ≤ d) (hn : N.Bounds n) (xs : List N.G)
    (hx : xs.length ≤ Fintype.card P ^ 2) :
    A.scanCost xs ≤ scanPrice.eval (workScale d) n := by
  let B := size d hn.large
  have hp : p ≤ B.value := hn.characteristic.trans ((Nat.le_add_right d 2).trans
    ((degree_le_request hd).trans ((request_le_work d).trans (parameter d hn.large))))
  have hm := hn.degree.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hw := hn.width.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hx' := hx.trans ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm)
  rw [scanCost,List.length_map,scanPrice,← value d hn.large 256]
  exact Expenses.labels_bound (B := B) hp hm hw hx'

set_option exponentiation.threshold 564 in
theorem prepare_priced (hd : 5 ≤ d) (hn : N.Bounds n) (s : List N.G)
    (hs : s.length ≤ Fintype.card P ^ 2) (t : List N.G)
    (ht : t.length ≤ Fintype.card P ^ 2) :
    A.prepareCost s t ≤ preparePrice.eval (workScale d) n := by
  let B := size d hn.large
  have hp : p ≤ B.value := hn.characteristic.trans ((Nat.le_add_right d 2).trans
    ((degree_le_request hd).trans ((request_le_work d).trans (parameter d hn.large))))
  have hm := hn.degree.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hw := hn.width.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hm' : Fintype.card P ^ 2 ≤ B.value^12 :=
    (Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm
  have hr : Atoms.budget d (Fintype.card P) ≤ B.value^13 := by
    rw [pow_succ]
    exact Nat.mul_le_mul hm'
      ((factorial_le_request d).trans ((request_le_work d).trans (parameter d hn.large)))
  unfold prepareCost scanCost
  rw [List.length_map,preparePrice,← value d hn.large 564]
  exact Expenses.both_bound (B := B) hp hm hw hr (ht.trans hm') (hs.trans hm')

end GI.Vector.Homogeneous.Relative
