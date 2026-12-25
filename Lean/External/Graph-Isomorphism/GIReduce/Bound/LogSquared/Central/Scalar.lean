module

public import GIReduce.Bound.LogSquared.Central.Diagonal

@[expose] public section

/-!
# Cost of the final scalar tests

There are at most n squared plus one digit attempts on a permutation
cover of degree n. Each uses the scalar domain, regardless of the
size of the packed permutation representation.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.LogSquaredBudget (domain domain_le sum product power constant)
open GI.FiniteAlgebra.Transport
variable {s : ℕ}

theorem dimension (h : N.Envelope k s) :
    N.dimension ≤ LogSquaredBudget (1*k) (2*k) s d :=
  (N.dimension_le h.card).trans ((Nat.pow_le_pow_left (Chief.log_domain d s) k).trans
    (power (domain_le d s) k))

theorem pointSquare (h : N.Envelope k s) :
    Fintype.card P ^ 2 ≤ LogSquaredBudget 0 12 s d := by
  exact power (h.degree.trans ((Nat.pow_le_pow_left (Nat.le_add_right s 2) _).trans
    (Exact.ordinary s d 6))) 2

def localA (k : ℕ) := (0+(0+1*(k+1))) + (1*k+0)*30
def localB (k : ℕ) := (1+(2+2*(k+1))+1) + (2*k+1+1)*30

theorem local_bound (h : N.Envelope k s) :
    Restriction.Problem.localBound d N.dimension ≤
      LogSquaredBudget (localA k) (localB k) s d := by
  have ht := (scalar h).trans (power (domain_le d s) (k+1))
  exact product (sum (constant 1 s d) (product (constant 2 s d) ht))
    (power (sum (dimension h) (constant 1 s d)) 30)

def digitA (k c : ℕ) := localA k + testA k c
def digitB (k c : ℕ) := (12+1+1) + (localB k+testB k c+1) + 1 + 1

variable [DecidableEq P] (C : Compact N r) (v w : N.V) (B : Cyclic.Block)
    (hs : N.action.Simple) (h : N.Envelope k s)

include h in
theorem adjustment (q : Option (GeneratorCoset N.G)) (hq : answers q = C.val.projective v w) :
    (C.val.adjust v w (engine B) hs q hq).charge ≤
      LogSquaredBudget (digitA k B.fee) (digitB k B.fee) s d := by
  cases q with
  | none => exact Nat.zero_le _
  | some z =>
    have hw : Short.Rate (engine B) (max 1 d * N.dimension)
        (LogSquaredBudget (testA k B.fee) (testB k B.fee) s d) :=
      Short.Rate.mono (rate B k d s) (scalar h)
    have ht := sum (product (sum (pointSquare h) (constant 1 s d))
      (sum (local_bound h) (le_refl (LogSquaredBudget (testA k B.fee) (testB k B.fee) s d))))
      (constant 1 s d)
    simp only [Nat.zero_add,Nat.add_zero] at ht
    exact ((C.val.residual v w z hq).run_cost (engine B) hs hw).trans ht

end GI.LogSquared.Central
