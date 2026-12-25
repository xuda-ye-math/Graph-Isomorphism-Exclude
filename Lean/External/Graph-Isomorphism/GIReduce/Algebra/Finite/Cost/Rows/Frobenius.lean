module

public import GIReduce.Algebra.Finite.Cost.Rows.Equations
public import GIReduce.Algebra.Finite.Selection.Frobenius

@[expose] public section

/-!
# Frobenius kernel and fixed-space computations

The prime is charged by value. Each application in the powering loop
is one algebra multiplication. We count even the multiplication by one.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Solvable

variable {A : Type*} [CommRing A]

def power (p : ℕ) (x : A) : ℕ → Plan (ZMod p) A A
  | 0 => .done 1
  | n+1 => (power p x n).bind fun y =>
      .ask (.apply (fun z => z*x) y) fun v => .done v.down

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A]

theorem power_run (x : A) (n : ℕ) : (power p x n).run service = x^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [power,Query.run_bind,ih,pow_succ]; rfl

theorem power_units (x : A) (n : ℕ) : units (power p x n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,units_bind,ih]; rfl

def action (fixed : Bool) (x : A) := if fixed then x^p - x else x^p

def coefficient (fixed : Bool) (c : A →ₗ[ZMod p] ZMod p) (x : A) :
    Plan (ZMod p) A (ZMod p) :=
  (power p x p).bind fun y =>
  .ask (.sub y (if fixed then x else 0)) fun z =>
  .ask (.probe c z.down) fun k => .done k.down

variable {p} (a : Coordinates (ZMod p) A) (fixed : Bool)

theorem coefficient_spec (c : A →ₗ[ZMod p] ZMod p) (x : A) :
    (coefficient p fixed c x).run service = c (action p fixed x) ∧
    units (coefficient p fixed c x) ≤ p+2 := by
  rw [coefficient,Query.run_bind,power_run,units_bind,power_units]
  refine ⟨?_,le_rfl⟩
  cases fixed <;> simp [Query.run,service,action]

def frobeniusRows : Plan (ZMod p) A (List A) :=
  direct.eliminate (fun c : A →ₗ[ZMod p] ZMod p => fun x => c (action p fixed x))
    (coefficient p fixed) a.gens a.tests

theorem frobeniusRows_spec :
    (frobeniusRows a fixed).run service = a.nullRows (action p fixed) ∧
    units (frobeniusRows a fixed) ≤ (5*a.gens.length+3)*a.tests.length*(p+2) :=
  direct.eliminate_spec (fun c : A →ₗ[ZMod p] ZMod p => fun x => c (action p fixed x))
    (coefficient p fixed) a.gens a.tests (Nat.succ_pos _) (fun c _ => coefficient_spec fixed c)

def basis : Plan (ZMod p) A (List A) :=
  (frobeniusRows a fixed).bind fun xs => extract xs a.tests

def basisUnits (p g t : ℕ) := (5*g+3)*t*(p+2) + (7*g+3)*t

theorem basis_units :
    units (basis a fixed) ≤ basisUnits p a.gens.length a.tests.length := by
  obtain ⟨he,h⟩ := frobeniusRows_spec a fixed
  rw [basis,units_bind,he]
  refine Nat.add_le_add h ?_
  apply (extract_units _ _).trans
  rw [a.nullRows_length]

theorem basis_fixed : (basis a true).run service = fixedRows a := by
  rw [basis,Query.run_bind,(frobeniusRows_spec a true).1,extract_run]
  rfl

theorem basis_nil : ((basis a false).run service).isEmpty = reducedTest a := by
  rw [basis,Query.run_bind,(frobeniusRows_spec a false).1,extract_run]
  rfl

end GI.FiniteAlgebra.RowProgram
