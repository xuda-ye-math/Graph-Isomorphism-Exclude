module

public import GITheory.Auxiliary.SingleExponential.Components.Common.Row

@[expose] public section

/-!
# Combining local tests while keeping the physical lift

Two passing units at a common label differ by a unit in the
intersection of the prescribed algebras. This remains true for
target tests, which use the translated row at the moved endpoint.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

structure Source (g : G) (p : Wˣ) : Prop where
  allowed : B.allows g p
  fits : ∀ z, B.correction (c z) allowed ∈ D.S z g

structure Target (g : G) (p : Wˣ) : Prop where
  allowed : B.allows g p
  fits : ∀ z, B.correction (c z) allowed ∈ D.T z g

abbrev anchors (g : G) : Values c := fun z => D.U z g

theorem source_iff {g : G} {p : Wˣ} (h : B.allows g p) :
    Source D g p ↔ (B.adjust h).val ∈ space D (anchors D g) := by
  rw [mem]
  exact ⟨fun h => h.fits, fun e => ⟨h,e⟩⟩

theorem target_iff (z : Z) (g : G) {b : (Corner (c z))ˣ} (hb : b ∈ D.T z g)
    (a : (Corner (c z))ˣ) :
    a ∈ D.T z g ↔ (a * b⁻¹).val ∈ D.K z := by
  rw [D.target_iff] at hb ⊢
  constructor
  · intro ha
    have h := (D.K z).mul_mem ha (Projection.inverse_mem (D.K z) hb)
    rwa [← Units.val_mul,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at h
  · intro ha
    have h := (D.K z).mul_mem ha hb
    rwa [← Units.val_mul,mul_assoc,inv_mul_cancel_left] at h

theorem shift_iff {p : Wˣ} (h : B.allows 1 p) :
    Target D 1 p ↔ (B.adjust h).val ∈ space D D.V := by
  rw [mem]
  exact ⟨fun e z => (target_iff D z 1 (D.target z) _).mp (e.fits z),
    fun e => ⟨h,fun z => (target_iff D z 1 (D.target z) _).mpr (e z)⟩⟩

theorem Source.one : Source D 1 1 := ⟨B.identity,D.one⟩

variable {D} {g h : G} {p q : Wˣ}

theorem Source.mul (a : Source D g p) (b : Source D h q) : Source D (g*h) (p*q) := by
  refine ⟨B.times a.allowed b.allowed,fun z => ?_⟩
  rw [B.correction_mul (D.step z g) (D.step (σ.act z g) h) a.allowed b.allowed]
  exact D.mul (a.fits z) (b.fits _)

theorem Source.inv (a : Source D g p) : Source D g⁻¹ p⁻¹ := by
  have t : Source D (g*g⁻¹) (p*p⁻¹) := by simpa using Source.one D
  refine ⟨B.inverse a.allowed,fun z => ?_⟩
  obtain ⟨w,rfl⟩ : ∃ w, σ.act w g = z := ⟨σ.act z g⁻¹,by rw [← σ.act_mul,inv_mul_cancel,σ.act_one]⟩
  apply D.cancel (a.fits w)
  rw [← B.correction_mul]
  exact t.fits w

theorem Source.target (a : Source D g p) (b : Target D h q) : Target D (g*h) (p*q) := by
  refine ⟨B.times a.allowed b.allowed,fun z => ?_⟩
  rw [B.correction_mul (D.step z g) (D.step (σ.act z g) h) a.allowed b.allowed]
  exact D.mul_target (a.fits z) (b.fits _)

theorem Source.ratio (a : Source D g p) (b : Source D g q) :
    (p*q⁻¹).val ∈ algebra D := by
  let u := Projection.restrictUnit B.coeff _ (B.quotient a.allowed b.allowed).1
  apply (project_iff D u.val).mpr
  apply (test D u.val).mpr
  intro z
  have h := D.ratio (a.fits z) (b.fits z)
  rw [B.correction_ratio] at h
  exact h

theorem Target.ratio (a : Target D g p) (b : Target D g q) :
    (p*q⁻¹).val ∈ algebra D := by
  let u := Projection.restrictUnit B.coeff _ (B.quotient a.allowed b.allowed).1
  apply (project_iff D u.val).mpr
  apply (test D u.val).mpr
  intro z
  have h := (target_iff D z g (b.fits z) _).mp (a.fits z)
  rw [B.correction_ratio] at h
  exact h

end GI.Auxiliary.SingleExponential.Components.Common
