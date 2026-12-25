module

public import GITheory.Auxiliary.SingleExponential.Operators.Fixed
public import GIReduce.Auxiliary.Projection.Specified

@[expose] public section

/-!
# A single correction at a specified label

Move the target backwards, apply the ordered cyclic-space alignment,
then read the resulting coefficient at the source identity coordinate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
variable [Algebra k C] [IsScalarTower k K C]

namespace Probe

variable {P} (T : Probe P)
    {q n m r : ℕ} [DecidableEq k] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (d : Basis (Fin q) (ZMod p) k)
    (b : Basis (Fin n) k V)
    (a : Basis (Fin m) k (actionOver k P.post).range)
    (e : Basis (Fin r) k (algebraOver k T.E))
    (x : V) (hx : P.read x = 1) (y : V) (g : G)

def align : Option (actionOver k P.post).rangeˣ := Side.firstUnit d b (Side.fixed (actionOver k P.post).range) a e
  x (P.ρ.act g⁻¹ y) 1

def witness : Option Cˣ := (T.align d b a e x y g).map (P.overUnits k hx).symm

variable [Finite C]

include hx in
theorem align_iff : (T.align d b a e x y g).isSome ↔ g ∈ T.question.solutions x y := by
  refine (Side.firstUnit_iff (A := Side.fixed (actionOver k P.post).range)
    (D := algebraOver k T.E) d b a e x (P.ρ.act g⁻¹ y) 1 (T.fixed_cross k)).trans ?_
  let _ : Module.Finite k (algebraOver k T.E) := Module.Finite.of_basis e
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨s,rfl⟩ := (P.overUnits k hx).surjective u
    exact ⟨s,(T.shifted k _ _ _ _).mpr (unit_test.mpr ⟨v,h⟩)⟩
  rintro ⟨s,hs⟩
  obtain ⟨v,hv⟩ := unit_test.mp ((T.shifted k _ _ _ _).mp hs)
  exact ⟨P.overUnits k hx s,v,hv⟩

theorem witness_iff : (T.witness d b a e x hx y g).isSome ↔ g ∈ T.question.solutions x y := by
  rw [witness,Option.isSome_map]
  exact T.align_iff d b a e x hx y g

theorem witness_some {s : Cˣ} (h : T.witness d b a e x hx y g = some s) :
    T.question.test x y g s := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨s,rfl⟩ := (P.overUnits k hx).surjective u
  have ok := Side.firstUnit_some (A := Side.fixed (actionOver k P.post).range)
    (D := algebraOver k T.E) d b a e x (P.ρ.act g⁻¹ y) 1 (T.fixed_cross k) hu
  rw [MulEquiv.symm_apply_apply,T.shifted k]
  exact ok

end Probe
end GI.Auxiliary.SingleExponential.Operators
