module

public import GIReduce.Algebra.Finite.CutLoop
public import GIReduce.Algebra.Finite.Quotient
public import GIReduce.Algebra.Finite.Radical

@[expose] public section

/-!
# Deciding conjugacy of complementary idempotents with a witness

Compute the radical, form quotient coordinates, run the semisimple cuts,
and lift the resulting involution to an exact intertwiner. Its square is
one modulo the radical, so the lifted intertwiner is a unit.
-/

noncomputable section

namespace GI.FiniteAlgebra.Cut

open Module

variable {A : Type*} [Ring A] {e f u : A}

def adjust (e f u : A) : A := f*u*e + (1-f)*u*(1-e)

theorem adjust_intertwines (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : A) :
    adjust e f u * e = f * adjust e f u := by
  rw [adjust, add_mul, mul_add, mul_assoc (f*u), show e*e=e from he,
    mul_assoc ((1-f)*u), he.one_sub_mul_self, mul_zero, ← mul_assoc f (f*u),
    ← mul_assoc f f u, show f*f=f from hf, ← mul_assoc f ((1-f)*u), ← mul_assoc f (1-f) u,
    hf.mul_one_sub_self, zero_mul, zero_mul]

theorem adjust_fixed (he : IsIdempotentElem e) (h : u*e = f*u) : adjust e f u = u := by
  have h₁ : f*u*e = f*u := by rw [← h, mul_assoc, show e*e=e from he]
  have h₂ : (1-f)*u*e = 0 := by rw [one_sub_mul, sub_mul, h₁, h, sub_self]
  rw [adjust, h₁, mul_one_sub, h₂, sub_zero, one_sub_mul, add_sub_cancel]

theorem adjust_map {B : Type*} [Ring B] (π : A →+* B) (he : IsIdempotentElem e)
    (h : π u * π e = π f * π u) : π (adjust e f u) = π u := by
  simp only [adjust, map_add, map_mul, map_sub, map_one]
  exact adjust_fixed (he.map π) h

theorem unit_of_residue_involution [IsArtinianRing A]
    (h : Ideal.Quotient.mk (Ring.jacobson A) u * Ideal.Quotient.mk (Ring.jacobson A) u = 1) :
    IsUnit u := by
  have hk : u ^ 2 - 1 ∈ Ring.jacobson A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, pow_two, map_mul, h, sub_self]
  have hu := (Radical.nilpotent_of_mem_jacobson hk).isUnit_one_add
  rwa [add_sub_cancel, isUnit_pow_iff (by decide : 2 ≠ 0)] at hu

variable {F : Type*} [Field F] [DecidableEq F] [Algebra F A] [DecidableEq A]

def quotientDecision (a : Coordinates F A) (xs : List A)
    (hs : rowSpan F xs = (Ring.jacobson A).restrictScalars F) (e f : A) :
    Option (A ⧸ Ring.jacobson A) :=
  let _ := (a.representatives_injective xs hs).decidableEq
  let π := Ideal.Quotient.mk (Ring.jacobson A)
  decideConjugacy (a.quotient xs hs) (π e) (π f)

def liftDecision (a : Coordinates F A) (xs : List A)
    (hs : rowSpan F xs = (Ring.jacobson A).restrictScalars F) (e f : A) : Option A :=
  (quotientDecision a xs hs e f).map fun w => adjust e f (a.representatives xs hs w)

variable (a : Coordinates F A) (xs : List A)
    (hs : rowSpan F xs = (Ring.jacobson A).restrictScalars F)

theorem liftDecision_sound [Module.Finite F A] (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hc : e+f=1) (h : liftDecision a xs hs e f = some u) :
    IsUnit u ∧ u*e=f*u := by
  let := IsArtinianRing.of_finite F A
  let := (a.representatives_injective xs hs).decidableEq
  let π := Ideal.Quotient.mk (Ring.jacobson A)
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
  have ht : π e + π f = 1 := by rw [← map_add, hc, map_one]
  obtain ⟨_,hi,h₂⟩ := decideConjugacy_some (a.quotient xs hs) (he.map π) (hf.map π) ht hw
  have hp : π (a.representatives xs hs w) = w := a.representatives_right xs hs w
  have heq : π (adjust e f (a.representatives xs hs w)) = w :=
    (adjust_map π he (by rw [hp]; exact hi)).trans hp
  refine ⟨unit_of_residue_involution ?_, adjust_intertwines he hf _⟩
  exact (congrArg₂ (· * ·) heq heq).trans h₂

theorem liftDecision_iff [Module.Finite F A] [Finite F] (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hc : e+f=1) :
    (liftDecision a xs hs e f).isSome ↔ Conjugate e f := by
  let := IsArtinianRing.of_finite F A
  let : Finite (A ⧸ Ring.jacobson A) := Module.finite_of_finite F
  let := (a.representatives_injective xs hs).decidableEq
  let π := Ideal.Quotient.mk (Ring.jacobson A)
  constructor
  · intro h
    exact ⟨_,liftDecision_sound a xs hs he hf hc (Option.some_get h).symm⟩
  · rintro ⟨v,hv,ht⟩
    have hsum : π e + π f = 1 := by rw [← map_add, hc, map_one]
    rw [liftDecision, Option.isSome_map]
    exact (decideConjugacy_iff (a.quotient xs hs) (he.map π) (hf.map π) hsum).mpr
      ⟨π v, hv.map π, by rw [← map_mul, ← map_mul, ht]⟩

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra (ZMod p) A]
    [IsScalarTower (ZMod p) F A] {k n : ℕ}
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F A)

def conjugacy (e f : A) : Option A :=
  liftDecision (Coordinates.fromBasis b) (Radical.radicalBasis d b)
    (Radical.radicalBasis_correct d b).2.2 e f

theorem conjugacy_some (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hc : e+f=1) (h : conjugacy d b e f = some u) : IsUnit u ∧ u*e=f*u := by
  let : Module.Finite F A := Module.Finite.of_basis b
  exact liftDecision_sound _ _ _ he hf hc h

theorem conjugacy_iff (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hc : e+f=1) : (conjugacy d b e f).isSome ↔ Conjugate e f := by
  let : Module.Finite F A := Module.Finite.of_basis b
  let : Module.Finite (ZMod p) F := Module.Finite.of_basis d
  let : Finite F := Module.finite_of_finite (ZMod p)
  exact liftDecision_iff _ _ _ he hf hc

end GI.FiniteAlgebra.Cut
