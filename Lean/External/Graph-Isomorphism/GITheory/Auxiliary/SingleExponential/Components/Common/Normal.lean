module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Pass

@[expose] public section

/-!
# A passing physical unit normalizes the joint coefficient algebra

Transport on a corner is conjugation by the chosen lift on the
ambient ring. Multiplying that lift by any permitted correction
preserves the same local condition. This proof works for singular
coefficient vectors as well as units.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

variable {D} {g : G} {p : Wˣ}

theorem conjugate_mem (h : B.allows g p) {x : W} (hx : x ∈ B.coeff) :
    p.val * x * (p⁻¹).val ∈ B.coeff := by
  obtain ⟨u,hu,rfl⟩ := (B.iff_unit _ _).mp h
  have a := B.coeff.mul_mem (B.coeff.mul_mem hu ((B.normal g).forward _ hx))
    (Projection.inverse_mem B.coeff hu)
  simpa only [Units.val_mul,mul_inv_rev,mul_assoc] using a

theorem conjugate_project {i j : B.Center} (e : B.labels.act i g = j)
    (h : B.allows g p) (a : B.coeff) :
    project F i ⟨_,conjugate_mem h a.property⟩ = B.bring e h (project F j a) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [B.bring_val,project_apply,project_apply]
  change (p.val * a.val * (p⁻¹).val) * i.val.val =
    p.val * (a.val * j.val.val) * (p⁻¹).val
  have hj : j.val.val = (p⁻¹).val * i.val.val * p.val := by rw [← e,B.moved h]
  rw [hj]
  simp only [mul_assoc,Units.mul_inv,mul_one]

theorem Source.bring (u : Source D g p) (z : Z) {a : Corner (c (σ.act z g))}
    (ha : a ∈ D.K (σ.act z g)) :
    B.bring (D.step z g) u.allowed a ∈ D.K z := by
  let b := B.correction (c z) u.allowed
  let v := D.U z g
  have h : (b*v⁻¹).val ∈ D.K z := u.fits z
  have h' := (D.K z).mul_mem ((D.K z).mul_mem h ((D.normal z g a).mp ha))
    (Projection.inverse_mem (D.K z) h)
  change (b*v⁻¹).val * (v.val * B.motion.pull (D.step z g) a * (v⁻¹).val) *
    ((b*v⁻¹)⁻¹).val ∈ D.K z at h'
  simp only [mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left] at h'
  rw [← mul_assoc] at h'
  exact h'

theorem Source.forward (u : Source D g p) (x : W) (hx : x ∈ algebra D) :
    p.val * x * (p⁻¹).val ∈ algebra D := by
  obtain ⟨a,ha,rfl⟩ := hx
  apply (project_iff D ⟨_,conjugate_mem u.allowed a.property⟩).mpr
  apply (test D _).mpr
  intro z
  rw [conjugate_project (D.step z g) u.allowed a]
  exact u.bring z ((test D a).mp ha _)

theorem Source.normal (u : Source D g p) : Normalizes (algebra D) p :=
  ⟨u.forward,u.inv.forward⟩

end GI.Auxiliary.SingleExponential.Components.Common
