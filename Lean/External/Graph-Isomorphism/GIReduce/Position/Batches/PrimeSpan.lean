module

public import GIReduce.Position.Batches.SpanTest
public import GIReduce.Algebra.Finite.ScalarRestriction
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Compare two extension-field spans with the prime-field unit solver

Only the two subspaces and the linear coefficient action are restricted.
The projective shift is evaluated in the original field first.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (g : H)

namespace PrimeSpan

variable [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) F C]
    [IsScalarTower (ZMod p) Cᵐᵒᵖ V]

def basis := (d.smulTower' b).reindex finProdFinEquiv

def expand := Transport.expandRows (Coordinates.fromBasis d).gens rs

def run : Option Cᵐᵒᵖ :=
  TwoCopies.unitTest ((basis d a).map (opLinearEquiv (ZMod p))) (coeffAction (ZMod p) C V)
    (Coordinates.fromBasis (basis d b)) (expand d rs) (expand d ts)
    (Basis.singleton (Fin 1) (ZMod p))

omit [IsScalarTower (ZMod p) F C] in
theorem maps (u : Cᵐᵒᵖ) :
    (rowSpan (ZMod p) (expand d rs)).map (coeffAction (ZMod p) C V u) =
      rowSpan (ZMod p) (expand d ts) ↔
    (rowSpan F rs).map (coeffAction F C V u) = rowSpan F ts := by
  rw [expand,expand,Transport.expandRows_span,Transport.expandRows_span]
  constructor
  · intro h
    exact Submodule.ext fun x => (Submodule.ext_iff.mp h x)
  · intro h
    exact Submodule.ext fun x => (Submodule.ext_iff.mp h x)

theorem success {u : Cᵐᵒᵖ} (h : run d a b rs ts = Option.some u) :
    IsUnit u ∧ (rowSpan F rs).map (coeffAction F C V u) = rowSpan F ts := by
  obtain ⟨hu,he⟩ := TwoCopies.unitTest_some _ _ _ _ _ _ h
  exact ⟨hu,(maps d rs ts u).mp he⟩

theorem exists_unit :
    (run d a b rs ts).isSome ↔
      ∃ u : Cᵐᵒᵖˣ, (rowSpan F rs).map (coeffAction F C V u.val) = rowSpan F ts := by
  rw [run,TwoCopies.unitTest_iff]
  exact exists_congr fun u => maps d rs ts u.val

end PrimeSpan

end GI.Position.Batches.Context
