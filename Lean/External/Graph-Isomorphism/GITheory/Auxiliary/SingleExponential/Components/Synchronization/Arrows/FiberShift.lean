module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Evaluate

@[expose] public section

/-!
# Changing the label before a fixed offset
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot GI.FiniteAlgebra

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]

section Motion

variable (M : Motion F ρ C) {i : I} {g : G} (h : ρ.act i g = i) (τ : G)

/-- The two transports end at the same corner. -/
def offsetMap : C i ≃ₐ[F] C i :=
  (M.pull (rfl : ρ.act i τ = _)).symm.trans (M.pull (chain h (rfl : ρ.act i τ = _)))

theorem offsetMap_eq (x : C i) :
    offsetMap M h τ x = ((M.twist h (rfl : ρ.act i τ = _))⁻¹).val *
      M.pull h x * (M.twist h (rfl : ρ.act i τ = _)).val := by
  let p : ρ.act i τ = ρ.act i τ := rfl
  have e := M.pull_comp h p ((M.pull p).symm x)
  rw [AlgEquiv.apply_symm_apply] at e
  rw [mul_assoc, e, Units.inv_mul_cancel_left]
  rfl

theorem offsetMap_center {x : C i} (hx : x ∈ Subalgebra.center F (C i)) :
    offsetMap M h τ x = M.pull h x := by
  rw [offsetMap_eq, ← (pull_center_mem M h hx).comm,mul_assoc,Units.inv_mul,mul_one]

theorem offsetMap_product (a b : (C i)ˣ) (x : C i) :
    ((M.mul h (rfl : ρ.act i τ = _) a b)⁻¹).val *
        (a.val * M.pull h x * (a⁻¹).val) * (M.mul h (rfl : ρ.act i τ = _) a b).val =
      offsetMap M h τ ((b⁻¹).val * x * b.val) := by
  have e : ((M.send h b)⁻¹).val = M.pull h (b⁻¹).val := by
    rw [← map_inv,Motion.send_val]
  rw [offsetMap_eq]
  simp only [Motion.mul,mul_inv_rev,Units.val_mul,e,Motion.send_val,map_mul,mul_assoc,
    Units.inv_mul_cancel_left]

end Motion

variable {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

/-- The operator seen in a leaf commutant is insensitive to replacing a
witness by the product of a source correction and a witness at the offset. -/
def StableWitness (V : ∀ z, G → (C (c z))ˣ) : Prop :=
  ∀ z g τ t, Commutes D z t →
    let a := M.mul (D.step z g) (D.step (σ.act z g) τ) (D.U z g) (V (σ.act z g) τ)
    (a⁻¹).val * t * a.val = ((V z (g * τ))⁻¹).val * t * (V z (g * τ)).val

theorem stable_source : StableWitness D D.U :=
  fun z g τ _ ht => source_conj D (D.mul (D.base z g) (D.base _ τ))
    (fun a ha => (ht a ha).symm)

theorem stable_target : StableWitness D (targetUnit D) :=
  fun z g τ _ ht => target_conj D (D.mul_target (D.base z g) (targetUnit_mem D _ τ))
    (fun a ha => (ht a ha).symm)

variable {z w : Z} {i : I} {g : G}

theorem along_formula (p : c z = i) (q : c w = i) (e : σ.act z g = w)
    (h : ρ.act i g = i) (x : C i) :
    along D p q e x = (eqUnit (F := F) p (D.U z g)).val * M.pull h x *
      ((eqUnit (F := F) p (D.U z g))⁻¹).val := by
  change eqAlg (F := F) p (carry D e (eqAlg (F := F) q.symm x)) = _
  rw [carry_apply,map_mul,map_mul,eqAlg_pull M p q,eqAlg_apply_symm,
    ← eqUnit_val,← eqUnit_val,map_inv]

theorem moveWitness (V : ∀ z, G → (C (c z))ˣ) (hv : StableWitness D V)
    (p : c z = i) (q : c w = i) (e : σ.act z g = w)
    (h : ρ.act i g = i) (τ : G) (x y : C i)
    (hx : Commutes D z (eqAlg (F := F) p.symm x)) (hy : along D p q e y = x) :
    ((eqUnit (F := F) p (V z (g * τ)))⁻¹).val * x * (eqUnit (F := F) p (V z (g * τ))).val =
      offsetMap M h τ (((eqUnit (F := F) q (V w τ))⁻¹).val * y *
        (eqUnit (F := F) q (V w τ)).val) := by
  subst w
  have r := congrArg (eqAlg (F := F) p) (hv z g τ _ hx)
  simp only [map_mul,eqAlg_apply_symm,← eqUnit_val,map_inv] at r
  have ek := (D.step (σ.act z g) τ).symm.trans (congrArg (fun j => ρ.act j τ) q)
  rw [← r,eqUnit_mul M p q ek (D.step z g) (D.step _ τ),← hy,along_formula D p q rfl h]
  exact offsetMap_product M h τ _ _ _

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
