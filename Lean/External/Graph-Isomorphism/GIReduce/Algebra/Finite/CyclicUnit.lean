module

public import GIReduce.Algebra.Finite.UnitLift

@[expose] public section

/-!
# Unit transport on a cyclic right module

The rows for vC are images of an algebra basis. Two linear systems seek
x and y such that vx = w and wy = v. If they both succeed, correction
in C produces a unit and its inverse. The two systems need no basis of
an annihilator or of a quotient.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module MulOpposite

variable {F A V : Type*} [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V]
  [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
  (b : Basis (Fin n) F A) (c : Coordinates F V) (v w : V)

def cyclicMap (F A : Type*) [Field F] [Ring A] [Algebra F A] [Module F V]
    [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V] (v : V) : A →ₗ[F] V :=
  (opLinearEquiv F).toLinearMap.smulRight v

theorem cyclicMap_apply (x : A) : cyclicMap F A v x = op x • v := rfl

def cyclicRows : List V :=
  (Coordinates.fromBasis b).gens.map (cyclicMap F A v)

theorem cyclicRows_length : (cyclicRows b v).length = n := by
  simp [cyclicRows, Coordinates.fromBasis]

theorem cyclicRows_correct (z : V) :
    z ∈ rowSpan F (cyclicRows b v) ↔ z ∈ Submodule.span Aᵐᵒᵖ {v} := by
  rw [cyclicRows, Coordinates.rowSpan_image, Coordinates.spans, Submodule.map_top,
    LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨op x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.unop,hx⟩

theorem cyclicRows_iff :
    rowSpan F (cyclicRows b v) = rowSpan F (cyclicRows b w) ↔
      ∃ u : Aˣ, op (u : A) • v = w := by
  let : Module.Finite F A := Module.Finite.of_basis b
  rw [← cyclic_eq_iff_unit F, SetLike.ext_iff, SetLike.ext_iff]
  simp only [cyclicRows_correct]

variable [DecidableEq F]

def cyclicUnit : Option Aˣ :=
  solvePair d b c (cyclicMap F A v) (cyclicMap F A w) w v

theorem cyclicUnit_correct :
    match cyclicUnit d b c v w with
    | none => ¬∃ u : Aˣ, op u.val • v = w
    | some u => op u.val • v = w := by
  cases h : cyclicUnit d b c v w with
  | none =>
    rintro ⟨u,hu⟩
    refine solvePair_none d b c (cyclicMap F A v) (cyclicMap F A w) _ _ h u.val
      (↑u⁻¹ : A) hu ?_
    rw [cyclicMap_apply, ← hu, ← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]
  | some u =>
    obtain ⟨x,y,hx,hy,rfl⟩ :=
      solvePair_some d b c (cyclicMap F A v) (cyclicMap F A w) _ _ h
    exact corrected_smul v w _ _ (adjust d b x) hx hy

theorem cyclicUnit_iff : (cyclicUnit d b c v w).isSome ↔
    rowSpan F (cyclicRows b v) = rowSpan F (cyclicRows b w) := by
  rw [cyclicRows_iff]
  have he := cyclicUnit_correct d b c v w
  cases h : cyclicUnit d b c v w with
  | none => rw [h] at he; exact iff_of_false (by simp) he
  | some u => rw [h] at he; exact iff_of_true rfl ⟨u,he⟩

end GI.FiniteAlgebra
