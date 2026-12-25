module

public import GIMachine.Auxiliary.SingleExponential.Operators.Child
public import GIMachine.Auxiliary.SingleExponential.Components.Service
public import GIReduce.Auxiliary.SingleExponential.Components.Nonfull
public import GIReduce.Auxiliary.SingleExponential.Operators.Cells
public import GIReduce.Auxiliary.SingleExponential.Operators.Probes

@[expose] public section

/-!
# Smaller requests at moving centers

All endpoint pairs share the same number of tails. The case of an
exact orbit search has zero recursive requests. A solver for the
compatible table restores a single non-full coset in the original
label group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest
open Recursion

variable {K C V : Type} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {G H : Type} [Group G] [Group H] {u n s p : ℕ}
    {ρ : RightAction G (Fin u)}
    {B : Coefficients K H C} {P : Anchor B V}
    (A : Chart ρ H) (Q : Question P) (x y : Fin u → V)

structure Queries (Q : Question P) (x y : Fin u → V) (s n p : ℕ) where
  count : ℕ
  bound : count ≤ (2 ^ (2*s) * u)^2
  job : Fin u → Fin u → Fin count → Double.Job
  size : ∀ i j r, 4 * (job i j r).degree ≤ 3*s
  rank : ∀ i j r, (job i j r).dimension = n
  env : ∀ i j r, (job i j r).env = p
  combine : ∀ i j, (∀ r, (job i j r).q.Reply) → Output (Q.solutions (x i) (y j))

namespace Queries

variable {Q x y} (W : Queries Q x y s n p)

abbrev Reply := ∀ i j r, (W.job i j r).q.Reply

theorem total : u*u*W.count ≤ 2^(4*s)*u^4 := by
  refine (Nat.mul_le_mul_left _ W.bound).trans_eq ?_
  rw [mul_pow,← pow_mul,show 2*s*2 = 4*s by omega]
  ring

end Queries

inductive Outcome (A : Chart ρ H) (P : Anchor B V) (x y : Fin u → V) (s n p : ℕ) where
  | proper (Q : Question P) (R : Relaxation A Q x y)
  | cut (Q : Question P) (strict : A.joint Q x y ≠ Set.univ) (W : Queries Q x y s n p)

variable [Fact p.Prime] [Module (ZMod p) V]

theorem positive (b : Basis (Fin n) (ZMod p) V)
    (strict : A.joint Q x y ≠ Set.univ) : 0 < n := by
  by_contra miss
  exact strict ((A.full Q x y).mpr fun i j => by
    by_contra h
    exact miss (AnchorRAM.positive b Q (x := x i) (y := y j) h))

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM.Moving
