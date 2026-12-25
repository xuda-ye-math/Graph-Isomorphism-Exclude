module

public import GIReduce.Algebra.Finite.Cost.Rows.Labels
public import GIReduce.Algebra.Finite.Cost.Rows.Carries
public import GIReduce.Algebra.Finite.Selection.Common

@[expose] public section

/-!
# Complete row calculation for inspecting a commuting operator algebra

The nilpotent case computes a common kernel. The reduced case computes
the values of the primitive labels. Both branches include their power
and coordinate tests, and the common kernel branch charges a second
computation of the Frobenius kernel rows.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Solvable
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {B : Subalgebra (ZMod p) (End (ZMod p) V)} [IsMulCommutative B]
    (a : Coordinates (ZMod p) V) (d : Coordinates (ZMod p) B)

def commonProbe (z : B × (V →ₗ[ZMod p] ZMod p)) (x : V) : Plan (ZMod p) V (ZMod p) :=
  .ask (.apply z.1.val x) fun y =>
  .ask (.probe z.2 y.down) fun k => .done k.down

def commonKernel (ys : List B) : Plan (ZMod p) V (List V) :=
  direct.eliminate (fun z : B × (V →ₗ[ZMod p] ZMod p) => ⇑(z.2.comp z.1.val))
    commonProbe a.gens (ys ×ˢ a.tests)

def commonUnits (g t b : ℕ) := (5*g+3)*(b*t)*2

theorem commonKernel_spec :
    (commonKernel a (nilRows d)).run service = commonRows a d ∧
    units (commonKernel a (nilRows d)) ≤ commonUnits a.gens.length a.tests.length d.gens.length := by
  have hl : (nilRows d ×ˢ a.tests).length = d.gens.length*a.tests.length := by
    rw [List.length_product,nilRows,d.nullRows_length]
  rw [commonUnits,← hl]
  exact direct.eliminate_spec (fun z : B × (V →ₗ[ZMod p] ZMod p) => ⇑(z.2.comp z.1.val))
    commonProbe a.gens (nilRows d ×ˢ a.tests) (by decide) (fun _ _ _ => ⟨rfl,le_rfl⟩)

def inspect : Combined (ZMod p) V B (List V ⊕ List B) :=
  (right.forward (basis d false)).bind fun zs =>
    if zs.isEmpty then
      (right.forward (projectors d)).bind fun ys => .done (.inr ys)
    else
      (right.forward (frobeniusRows d false)).bind fun ys =>
      (left.forward (commonKernel a ys)).bind fun xs => .done (.inl xs)

def inspectUnits (p g t b e : ℕ) :=
  basisUnits p b e + max (projectionUnits p b e) ((5*b+3)*e*(p+2) + commonUnits g t b)

variable [DecidableEq B] [Finite B]

theorem inspect_spec :
    (inspect a d).run pair =
      (if reducedTest d then Sum.inr (projections d) else Sum.inl (commonRows a d)) ∧
    ((inspect a d).requests pair).length ≤
      inspectUnits p a.gens.length a.tests.length d.gens.length d.tests.length := by
  rw [inspect,Query.run_bind,Query.requests_bind,Port.forward_run,List.length_append,Port.forward_units,basis_nil,
    inspectUnits]
  split
  next h =>
    have := (reducedTest_iff d).mp h
    rw [Query.run_bind,Query.requests_bind,Port.forward_run,
      Query.requests,List.append_nil,Port.forward_units]
    exact ⟨congrArg Sum.inr (projectors_spec d).1,
      Nat.add_le_add (basis_units d false) ((projectors_spec d).2.trans (le_max_left _ _))⟩
  next h =>
    have he : (frobeniusRows d false).run service = nilRows d := (frobeniusRows_spec d false).1
    rw [Query.run_bind,Query.requests_bind,Port.forward_run,List.length_append,Port.forward_units,he,
      Query.run_bind,Query.requests_bind,Port.forward_run,
      Query.requests,List.append_nil,Port.forward_units]
    exact ⟨congrArg Sum.inl (commonKernel_spec a d).1,
      Nat.add_le_add (basis_units d false) ((Nat.add_le_add (frobeniusRows_spec d false).2
        (commonKernel_spec a d).2).trans (le_max_right _ _))⟩

end GI.FiniteAlgebra.RowProgram
