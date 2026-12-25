module

public import GIReduce.Vector.Affine.Digit.Restart

@[expose] public section

/-!
# Charging successful and failed scalar digit tests

A test pays for one kernel computation, both marking lists and one
short-domain intersection. The same charge applies when it fails.
-/

namespace GI.Vector.Affine.Short

open GI.Faithful

def Rate (E : Engine) (m W : ℕ) := ∀ {n : ℕ}, n ≤ m →
  ∀ s t : GeneratorCoset (Perm n), (run s t E).2 ≤ W

theorem Rate.mono {E : Engine} {m W n : ℕ} (h : Rate E m W) (hl : n ≤ m) :
    Rate E n W := fun hn => h (hn.trans hl)

end GI.Vector.Affine.Short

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

def localBound (d m : ℕ) := (1+2*(max 1 d*m)) * (m+1)^30

structure Ledger (T : C.Problem v) (E : Short.Engine) (k : ℕ) where
  answer : Option (GeneratorCoset N.G)
  exact : answers answer = T.solutions
  tests : ℕ
  work : ℕ
  count : tests ≤ k
  cost : ∀ W, Short.Rate E (max 1 d * N.dimension) W →
    work ≤ tests * (localBound d N.dimension + W) + 1

namespace Violation

variable {T} (z : T.Violation) (E : Short.Engine)

def charge := z.kernelRun.work + (z.testsCost v (fun _ => rfl) +
  z.testsCost T.target T.compatible) + (z.compare E).2

theorem charge_bound {W : ℕ} (h : Short.Rate E (max 1 d * N.dimension) W) :
    z.charge E ≤ localBound d N.dimension + W := by
  have h₁ := z.kernel_bound
  have h₂ := z.tests_bound v (fun _ => rfl)
  have h₃ := z.tests_bound T.target T.compatible
  have hw : (z.compare E).2 ≤ W := by
    erw [compare]
    cases z.allowed
    · exact Nat.zero_le _
    · exact h z.degree _ _
  rw [charge,localBound,add_mul,one_mul,mul_assoc 2,two_mul]
  exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)) hw

end Violation
end Problem
end Restriction
end GI.Vector.Affine.Frame
