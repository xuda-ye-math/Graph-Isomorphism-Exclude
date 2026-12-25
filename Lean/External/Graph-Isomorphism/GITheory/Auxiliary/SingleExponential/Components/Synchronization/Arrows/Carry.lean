module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Relax
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Rows

@[expose] public section

/-!
# Transport of operators in the leaf commutants

Two correction units at the same label differ by a unit of the leaf
algebra. Conjugation by the product correction therefore gives the
same map on the commutant as conjugation by the chosen correction at
the product label. This removes the projective defect on the tests.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module

section Transport

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) {z w u : Z} {g h : G}

include D in
theorem path (p : σ.act z g = w) : ρ.act (c z) g = c w :=
  (D.step z g).trans (congrArg c p)

/-- A pullback with both endpoints explicit. -/
def carry (p : σ.act z g = w) : C (c w) ≃ₐ[F] C (c z) :=
  (M.pull (path D p)).trans (conjAlgEquiv (D.U z g))

theorem carry_apply (p : σ.act z g = w) (x : C (c w)) :
    carry D p x = (D.U z g).val * M.pull (path D p) x * ((D.U z g)⁻¹).val := rfl

theorem carry_label {k : G} (e : g = k) (p : σ.act z g = w) (q : σ.act z k = w) :
    carry D p = carry D q := by
  subst k
  rfl

theorem carry_kernel (p : σ.act z g = w) (x : C (c w)) :
    x ∈ D.K w ↔ carry D p x ∈ D.K z := by
  subst w
  exact D.normal z g x

def Commutes (z : Z) (x : C (c z)) : Prop := ∀ a ∈ D.K z, x * a = a * x

theorem carry_commutes (p : σ.act z g = w) (x : C (c w)) :
    Commutes D w x ↔ Commutes D z (carry D p x) := by
  constructor
  · intro hx a ha
    obtain ⟨b, rfl⟩ := (carry D p).surjective a
    rw [← map_mul, ← map_mul, hx b ((carry_kernel D p b).mpr ha)]
  · intro hx a ha
    apply (carry D p).injective
    rw [map_mul, map_mul, hx _ ((carry_kernel D p a).mp ha)]

theorem carry_intertwines (p : σ.act z g = w) (x : C (c w)) :
    carry D p x * (D.U z g).val = (D.U z g).val * M.pull (path D p) x := by
  rw [carry_apply, mul_assoc, Units.inv_mul, mul_one]

/-- The correction in this equation may be any passing one. -/
theorem carry_witness (p : σ.act z g = w) {x : C (c w)} (hx : Commutes D w x)
    {a : (C (c z))ˣ} (ha : a ∈ D.S z g) :
    carry D p x * a.val = a.val * M.pull (path D p) x := by
  have he := (carry_commutes D p x).mp hx (a * (D.U z g)⁻¹).val ha
  have hh := congrArg (fun r => r * (D.U z g).val) he
  dsimp only [Units.val_mul] at hh
  rw [mul_assoc, mul_assoc a.val, Units.inv_mul, mul_one, mul_assoc,
    carry_intertwines D p x, ← mul_assoc, mul_assoc a.val, Units.inv_mul, mul_one] at hh
  exact hh

theorem carry_chain (p : σ.act z g = w) (q : σ.act w h = u)
    {x : C (c u)} (hx : Commutes D u x) :
    carry D (chain p q) x = carry D p (carry D q x) := by
  let a := M.mul (path D p) (path D q) (D.U z g) (D.U w h)
  have ha : a ∈ D.S z (g*h) := by
    subst u
    subst w
    exact D.product z g h
  apply a.mul_left_inj.mp
  rw [carry_witness D (chain p q) hx ha]
  change (D.U z g).val * M.pull (path D p) (D.U w h).val *
      (M.twist (path D p) (path D q)).val * M.pull (chain (path D p) (path D q)) x =
    carry D p (carry D q x) * ((D.U z g).val * M.pull (path D p) (D.U w h).val *
      (M.twist (path D p) (path D q)).val)
  rw [mul_assoc, ← M.pull_comp, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    carry_intertwines, mul_assoc (D.U z g).val, ← map_mul, ← carry_intertwines D q x,
    map_mul, ← mul_assoc]

theorem carry_one {x : C (c z)} (hx : Commutes D z x) : carry D (σ.act_one z) x = x := by
  let p := σ.act_one z
  have h := carry_chain D p p hx
  rw [carry_label D (one_mul (1 : G)) _ p] at h
  exact (carry D p).injective h.symm

end Transport

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
