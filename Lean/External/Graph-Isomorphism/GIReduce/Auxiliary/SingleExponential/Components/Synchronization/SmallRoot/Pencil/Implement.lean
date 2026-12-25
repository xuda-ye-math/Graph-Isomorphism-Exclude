module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Transfer
public import GIReduce.Algebra.Finite.Nonunit.Rows
public import GIReduce.Algebra.Finite.UnitLift
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

/-!
# Recovering a conjugating unit from an inner automorphism

Solve the linear equations `x y = f(y) x` on the supplied basis. If
`f` is conjugation by a unit `u`, then `u⁻¹ x` belongs to the center.
Simplicity makes every nonzero such solution invertible. This lets
the elimination use the first nonzero row, without access to `u`.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open Module GI.FiniteAlgebra

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

namespace Intertwining

variable (d : Coordinates F A) (f : A ≃ₐ[F] A)

def probes : List (A →ₗ[F] F) :=
  (d.gens ×ˢ d.tests).map fun z => z.2.comp
    (LinearMap.mulRight F z.1 - LinearMap.mulLeft F (f z.1))

def solutions [DecidableEq F] : List A :=
  kernelRows d.gens ((probes d f).map fun t : A →ₗ[F] F => ⇑t)

theorem solutions_iff [DecidableEq F] (x : A) :
    x ∈ rowSpan F (solutions d f) ↔ ∀ y, x * y = f y * x := by
  have ht (g : A → F) (hg : g ∈ (probes d f).map fun t : A →ₗ[F] F => ⇑t) : LinearOnSpace ⊤ g := by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact linearOnSpace_of_linearMap t _
  rw [solutions, kernelRows_correct ht le_top, d.spans, and_iff_right Submodule.mem_top]
  constructor
  · intro h
    let T := LinearMap.mulLeft F x - (LinearMap.mulRight F x).comp f.toLinearMap
    have he (v : A) (hv : v ∈ d.gens) : T v = 0 := by
      apply d.separates
      intro t hp
      exact h _ (List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨(v, t), List.mem_product.mpr ⟨hv, hp⟩, rfl⟩, rfl⟩)
    exact fun y => sub_eq_zero.mp (d.zero_of_gens T he y)
  · intro h g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    obtain ⟨⟨y, k⟩, _, rfl⟩ := List.mem_map.mp ht
    change k (x * y - f y * x) = 0
    rw [h, sub_self, map_zero]

variable [IsSimpleRing A]

private theorem central_unit {x : A} (hx : x ≠ 0) (hc : ∀ y : A, y * x = x * y) :
    IsUnit x := by
  have hm := Subring.mem_center_iff.mpr hc
  have hn : (⟨x, hm⟩ : Subring.center A) ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := (IsSimpleRing.isField_center A).mul_inv_cancel hn
  have h1 : x * b.val = 1 := congrArg Subtype.val hb
  exact ⟨⟨x, b.val, h1, by rw [hc]; exact h1⟩, rfl⟩

variable (h : ∃ u : Aˣ, f = Ideals.inner F u)

include h in
theorem unit {x : A} (hx : x ≠ 0) (he : ∀ y, x * y = f y * x) : IsUnit x := by
  obtain ⟨u, rfl⟩ := h
  have hn : (u⁻¹).val * x ≠ 0 := fun hz =>
    hx (by simpa only [Units.mul_inv_cancel_left, mul_zero] using
      congrArg (u.val * ·) hz)
  have hc (y : A) : y * ((u⁻¹).val * x) = ((u⁻¹).val * x) * y := by
    rw [mul_assoc (u⁻¹).val x y, he y]
    change _ = (u⁻¹).val * (u.val * y * (u⁻¹).val * x)
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hu := u.isUnit.mul (central_unit hn hc)
  rwa [← mul_assoc, Units.mul_inv, one_mul] at hu

variable [DecidableEq F]

def first := Nonunit.witness d (solutions d f)

include h in
theorem found :
    first d f = some ((first d f).getD 0) ∧
    IsUnit ((first d f).getD 0) ∧
    ∀ y, (first d f).getD 0 * y = f y * (first d f).getD 0 := by
  cases e : first d f with
  | some x =>
    obtain ⟨hm, hn⟩ := Nonunit.witness_some d e
    have he := (solutions_iff d f x).mp (row_mem hm)
    exact ⟨rfl, unit f h hn he, he⟩
  | none =>
    obtain ⟨u, rfl⟩ := h
    have hm : u.val ∈ rowSpan F (solutions d (Ideals.inner F u)) := by
      apply (solutions_iff ..).mpr
      intro y
      change u.val * y = u.val * y * (u⁻¹).val * u.val
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [Nonunit.witness_none d e, Submodule.mem_bot] at hm
    exact (u.ne_zero hm).elim

end Intertwining

open Intertwining

variable [IsSimpleRing A] [DecidableEq F] {n : ℕ}
    (b : Basis (Fin n) F A) (f : A ≃ₐ[F] A) (h : ∃ u : Aˣ, f = Ideals.inner F u)

/-- Deterministic first solution with inverse calculated in the input basis. -/
def implement : Aˣ :=
  withInverse b _ (found (Coordinates.fromBasis b) f h).2.1

theorem implement_spec : f = Ideals.inner F (implement b f h) := by
  ext y
  let u := implement b f h
  have he : u.val * y = f y * u.val := (found (Coordinates.fromBasis b) f h).2.2 y
  change f y = u.val * y * (u⁻¹).val
  rw [he, mul_assoc, Units.mul_inv, mul_one]

theorem implement_eq : first (Coordinates.fromBasis b) f = some (implement b f h).val :=
  (found (Coordinates.fromBasis b) f h).1

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
