module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Commutant
public import GITheory.Auxiliary.SingleExponential.Operators.Rule
public import GITheory.Auxiliary.SingleExponential.Operators.Question

@[expose] public section

/-!
# Operator equations at a small root

Conjugation by any unit of a leaf coset agrees with conjugation by the
chosen witness on every element commuting with the leaf algebra. This is
the source operator equation of the small-root test, and the target
equation follows by composing with the fixed target transfer. In the
identity-coordinate problem of an operator pencil, one value of the source
evaluation outside the center makes its coefficient algebra proper.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

section Conjugation

variable {F C : Type*} [Field F] [Ring C] [Algebra F C]

/-- Two units in one left coset of `K` conjugate the commutant of `K` in the same way. -/
theorem conj_eq_of_coset (K : Subalgebra F C) {t : C} (ht : ∀ e ∈ K, e * t = t * e)
    {a u : Cˣ} (h : (a * u⁻¹).val ∈ K) :
    (a⁻¹).val * t * a.val = (u⁻¹).val * t * u.val := by
  obtain ⟨k, rfl⟩ : ∃ k : Cˣ, a = k * u := ⟨a * u⁻¹, (inv_mul_cancel_right a u).symm⟩
  rw [mul_inv_cancel_right] at h
  have hk := ht _ h
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]
  rw [← mul_assoc t, ← hk, mul_assoc, Units.inv_mul_cancel_left]

end Conjugation

section Leaves

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

/-- The source operator equation for an element commuting with the leaf algebra. -/
theorem source_conj {z : Z} {g : G} {a : (C (c z))ˣ} (ha : a ∈ D.S z g)
    {t : C (c z)} (ht : ∀ e ∈ D.K z, e * t = t * e) :
    (a⁻¹).val * t * a.val = ((D.U z g)⁻¹).val * t * (D.U z g).val :=
  conj_eq_of_coset (D.K z) ht ha

/-- The chosen target witness at a label. -/
def targetUnit (z : Z) (g : G) : (C (c z))ˣ :=
  M.mul (D.step z g) (ρ.act_one _) (D.U z g) (D.V (σ.act z g))

theorem targetUnit_mem (z : Z) (g : G) : targetUnit D z g ∈ D.T z g :=
  ⟨_, D.base z g, rfl⟩

/-- The target operator equation for an element commuting with the leaf algebra. -/
theorem target_conj {z : Z} {g : G} {b : (C (c z))ˣ} (hb : b ∈ D.T z g)
    {t : C (c z)} (ht : ∀ e ∈ D.K z, e * t = t * e) :
    (b⁻¹).val * t * b.val =
      ((targetUnit D z g)⁻¹).val * t * (targetUnit D z g).val := by
  obtain ⟨a, ha, rfl⟩ := hb
  have key : ∀ r : C (c z), (a⁻¹).val * (t * (a.val * r)) =
      ((D.U z g)⁻¹).val * (t * ((D.U z g).val * r)) := by
    intro r
    rw [← mul_assoc, ← mul_assoc, source_conj D ha ht, mul_assoc, mul_assoc]
  simp only [targetUnit, Motion.mul, mul_inv_rev, Units.val_mul, mul_assoc]
  rw [key]

end Leaves

section Pencil

variable {K G C D : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup D] [Module K D] (B : Coefficients K G C) (ρ : Semi B.σ D)
    (t : D) (ht : ∀ g, ρ.act g t = t)

theorem mem_pencil_centralizer (x : D →ₗ[K] C) (a : C) :
    a ∈ (Pencil.anchor B ρ t ht).centralizer x ↔ ∀ v, x v * a = a * x v :=
  ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext h⟩

/-- A value of the evaluation not commuting with some coefficient makes the
coefficient algebra of the pencil proper. -/
theorem pencil_centralizer_ne_top (x : D →ₗ[K] C) {v : D} {a : C}
    (h : x v * a ≠ a * x v) : (Pencil.anchor B ρ t ht).centralizer x ≠ ⊤ := fun e =>
  h ((mem_pencil_centralizer B ρ t ht x a).mp (e ▸ Algebra.mem_top) v)

end Pencil

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
