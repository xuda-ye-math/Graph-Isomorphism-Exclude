module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Carry
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Aligned

@[expose] public section

/-!
# Removing the common twist on a field-fixing branch

Fix the corner and write the label as a product of a field-fixing
element and a right offset. An inner automorphism witnesses the first
pullback. It changes the unknown unit by one common right factor.
The actual tests at the children use only the original pullbacks and
the target witnesses at the offset.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) {i : I} {z w : Z} {g : G}

/-- The displayed correction at the offset, in the common corner. -/
def offset (q : c w = i) (τ : G) : (C i)ˣ :=
  eqUnit (F := F) q (targetUnit D w τ)

/-- The conjugating unit is used only in the exactness proof. -/
def conjugator (p : c z = i) (g : G) (s : (C i)ˣ) : (C i)ˣ :=
  eqUnit (F := F) p (D.U z g) * s

def along (p : c z = i) (q : c w = i) (e : σ.act z g = w) : C i ≃ₐ[F] C i :=
  ((eqAlg (F := F) q.symm).trans (carry D e)).trans (eqAlg (F := F) p)

theorem along_apply (p : c z = i) (q : c w = i) (e : σ.act z g = w)
    (h : ρ.act i g = i) {s : (C i)ˣ} (hs : M.pull h = inner F s) (x : C i) :
    along D p q e x = inner F (conjugator D p g s) x := by
  change eqAlg (F := F) p (carry D e (eqAlg (F := F) q.symm x)) = _
  rw [carry_apply, map_mul, map_mul, eqAlg_pull M p q, eqAlg_apply_symm, hs]
  change _ = (conjugator D p g s).val * x * ((conjugator D p g s)⁻¹).val
  simp only [conjugator, mul_inv_rev, Units.val_mul, ← map_inv, eqUnit_val, mul_assoc]
  rw [show inner F s x = s.val * x * (s⁻¹).val from rfl, mul_assoc, mul_assoc]

def factor (M : Motion F ρ C) (h : ρ.act i g = i) (s : (C i)ˣ) (τ : G) : (C i)ˣ :=
  (M.twist h (rfl : ρ.act i τ = _))⁻¹ * s

private theorem witness (p : c z = i) (q : c w = i) (e : σ.act z g = w)
    (h : ρ.act i g = i) (τ : G) :
    eqUnit (F := F) p.symm
      (M.mul h (rfl : ρ.act i τ = _) (eqUnit (F := F) p (D.U z g)) (offset D q τ))
        ∈ D.T z (g * τ) := by
  subst w
  have a := D.mul_target (D.base z g) (targetUnit_mem D (σ.act z g) τ)
  rw [M.mul_end _ _ (rfl : ρ.act (c (σ.act z g)) τ = _)] at a
  have b := eqUnit_mul M p q (congrArg (fun j => ρ.act j τ) q) (D.step z g)
    (rfl : ρ.act (c (σ.act z g)) τ = _) (D.U z g) (targetUnit D (σ.act z g) τ)
  rw [offset, ← b, eqUnit_symm_apply]
  exact a

theorem offset_iff [∀ i, Finite (C i)] (p : c z = i) (q : c w = i)
    (e : σ.act z g = w) (h : ρ.act i g = i) {s : (C i)ˣ}
    (hs : M.pull h = inner F s) (τ : G) (a : (C i)ˣ) :
    eqUnit (F := F) p.symm a ∈ D.T z (g * τ) ↔
      eqAlg (F := F) p.symm
        (a * factor M h s τ * (conjugator D p g s * offset D q τ)⁻¹).val ∈ D.K z := by
  have he : M.send h (offset D q τ) = s * offset D q τ * s⁻¹ := by
    apply Units.ext
    rw [Motion.send_val, hs]
    rfl
  rw [target_iff_single D _ _ (witness D p q e h τ), ← map_inv, ← map_mul, eqUnit_val,
    Motion.mul, he, conjugator, factor]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
