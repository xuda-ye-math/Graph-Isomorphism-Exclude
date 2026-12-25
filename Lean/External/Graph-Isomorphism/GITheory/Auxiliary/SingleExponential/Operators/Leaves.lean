module

public import GITheory.Auxiliary.SingleExponential.Operators.Motion
public import GITheory.Auxiliary.Projection.Preserve

@[expose] public section

/-!
# Leaf cosets on the native simple factors

All displayed units are *corrections* on the left of the fixed lift.
The input laws only concern the chosen source witnesses and their
conjugation on the full linear algebras. They imply the composition,
cancellation and target transport laws for arbitrary passes.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

structure Leaves (M : Motion F ρ C) (σ : RightAction G Z) (c : Z → I) where
  equivariance : ∀ z g, c (σ.act z g) = ρ.act (c z) g
  K : ∀ z, Subalgebra F (C (c z))
  proper : ∀ z, K z ≠ ⊤
  U : ∀ z, G → (C (c z))ˣ
  V : ∀ z, (C (c z))ˣ
  identity : ∀ z, (M.unit (c z) * (U z 1)⁻¹).val ∈ K z
  product : ∀ z g h, (M.mul (equivariance z g).symm (equivariance (σ.act z g) h).symm
    (U z g) (U (σ.act z g) h) * (U z (g * h))⁻¹).val ∈ K z
  normal : ∀ z g (x : C (c (σ.act z g))), x ∈ K (σ.act z g) ↔
    (U z g).val * M.pull (equivariance z g).symm x * ((U z g)⁻¹).val ∈ K z

namespace Leaves

variable {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) {z : Z} {g h : G}

include D in
theorem step (z : Z) (g : G) : ρ.act (c z) g = c (σ.act z g) :=
  (D.equivariance z g).symm

def S (z : Z) (g : G) : Set (C (c z))ˣ :=
  {a | (a * (D.U z g)⁻¹).val ∈ D.K z}

def T (z : Z) (g : G) : Set (C (c z))ˣ :=
  (fun a => M.mul (D.step z g) (ρ.act_one _) a (D.V (σ.act z g))) '' D.S z g

theorem base (z : Z) (g : G) : D.U z g ∈ D.S z g := by
  change (D.U z g * (D.U z g)⁻¹).val ∈ D.K z
  rw [mul_inv_cancel]
  exact (D.K z).one_mem

theorem one (z : Z) : M.unit (c z) ∈ D.S z 1 := D.identity z

theorem target (z : Z) : D.V z ∈ D.T z 1 := by
  refine ⟨_,D.one z,?_⟩
  have h : ∀ w (e : w = z), M.mul (show ρ.act (c z) 1 = c w by rw [e,ρ.act_one])
      (ρ.act_one _) (M.unit (c z)) (D.V w) = D.V z := by
    rintro _ rfl
    exact M.unit_mul _ _
  exact h _ (σ.act_one z)

theorem of_ratio {a b : (C (c z))ˣ} (hb : b ∈ D.S z g)
    (he : (a * b⁻¹).val ∈ D.K z) : a ∈ D.S z g := by
  have h := (D.K z).mul_mem he (show (b * (D.U z g)⁻¹).val ∈ D.K z from hb)
  rwa [← Units.val_mul, mul_assoc, inv_mul_cancel_left] at h

theorem mul {a : (C (c z))ˣ} {b : (C (c (σ.act z g)))ˣ}
    (ha : a ∈ D.S z g) (hb : b ∈ D.S (σ.act z g) h) :
    M.mul (D.step z g) (D.step (σ.act z g) h) a b ∈ D.S z (g * h) := by
  apply D.of_ratio (D.product z g h)
  rw [M.ratio]
  exact (D.K z).mul_mem ha ((D.normal z g _).mp hb)

theorem mul_target {a : (C (c z))ˣ} {b : (C (c (σ.act z g)))ˣ}
    (ha : a ∈ D.S z g) (hb : b ∈ D.T (σ.act z g) h) :
    M.mul (D.step z g) (D.step (σ.act z g) h) a b ∈ D.T z (g * h) := by
  obtain ⟨b,hb,rfl⟩ := hb
  refine ⟨_,D.mul ha hb,?_⟩
  have transfer (w : Z) (p : ρ.act (c z) (g * h) = c w)
      (hw : w = σ.act (σ.act z g) h) :
      M.mul p (ρ.act_one _) (M.mul (D.step z g) (D.step (σ.act z g) h) a b) (D.V w) =
        M.mul (chain (D.step z g) (D.step (σ.act z g) h)) (ρ.act_one _)
          (M.mul (D.step z g) (D.step (σ.act z g) h) a b) (D.V (σ.act (σ.act z g) h)) := by
    subst w
    rfl
  refine (transfer _ (D.step z (g*h)) (σ.act_mul z g h)).trans ?_
  simpa only [mul_one] using M.assoc (D.step z g) (D.step (σ.act z g) h)
    (ρ.act_one _) a b (D.V (σ.act (σ.act z g) h))

variable [∀ i, Finite (C i)]

theorem ratio {a b : (C (c z))ˣ} (ha : a ∈ D.S z g) (hb : b ∈ D.S z g) :
    (a * b⁻¹).val ∈ D.K z := by
  have h := (D.K z).mul_mem (show (a * (D.U z g)⁻¹).val ∈ D.K z from ha)
    (Projection.inverse_mem (D.K z) hb)
  rwa [← Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h

theorem cancel {a : (C (c z))ˣ} {b : (C (c (σ.act z g)))ˣ}
    (ha : a ∈ D.S z g)
    (he : M.mul (D.step z g) (D.step (σ.act z g) h) a b ∈ D.S z (g * h)) :
    b ∈ D.S (σ.act z g) h := by
  have e := D.ratio he (D.product z g h)
  rw [M.ratio] at e
  have h' := (D.K z).mul_mem (Projection.inverse_mem (D.K z) ha) e
  rw [← Units.val_mul, inv_mul_cancel_left] at h'
  exact (D.normal z g _).mpr h'

theorem inverse {a : (C (c z))ˣ} (ha : a ∈ D.S z g) :
    ∃ b ∈ D.S (σ.act z g) g⁻¹, M.mul (D.step z g) (D.step (σ.act z g) g⁻¹) a b =
      M.unit (c z) := by
  obtain ⟨b,hb⟩ := M.exists_inverse (D.step z g) a
  rw [M.mul_end _ _ (D.step (σ.act z g) g⁻¹)] at hb
  refine ⟨b,D.cancel ha ?_,hb⟩
  rw [hb, mul_inv_cancel]
  exact D.one z

end Leaves

end GI.Auxiliary.SingleExponential.Operators
