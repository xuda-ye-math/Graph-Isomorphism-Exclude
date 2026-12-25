module

public import GIReduce.LogSquared.Coordinates.FrameEntry

@[expose] public section

/-! # Both directions of the frame from one ordered nonzero entry -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates.Decompose Module
open scoped _root_.Classical
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n m : ℕ} (b : Basis (Fin n) F V) (c : Basis (Fin m) F W) (e : V ≃ₗ[F] W)

def corner (j : Fin n) : Fin m × Fin m :=
  finProdFinEquiv.symm (first_corner b c e j).choose

theorem corner_ne (j : Fin n) :
    conjugated b c e j j (corner b c e j).1 (corner b c e j).2 ≠ 0 :=
  of_decide_eq_true (List.find?_some (p := cornerTest b c e j)
    (first_corner b c e j).choose_spec)

def weight (j : Fin n) : Fˣ :=
  Units.mk0 (b.repr (e.symm (c (corner b c e j).2)) j) (by
    have h := corner_ne b c e j
    rw [rank_one] at h
    exact left_ne_zero_of_mul h)

def normalized (j : Fin n) : V ≃ₗ[F] W :=
  e.trans (LinearEquiv.smulOfUnit (weight b c e j))

theorem normalized_apply (j : Fin n) (v : V) :
    normalized b c e j v = (weight b c e j : F) • e v := rfl

theorem forward_entry (j k : Fin n) (r : Fin m) :
    c.repr (normalized b c e j (b k)) r =
      conjugated b c e k j r (corner b c e j).2 := by
  rw [normalized_apply, map_smul, Finsupp.smul_apply,smul_eq_mul,rank_one]
  rfl

theorem backward_entry (j k : Fin n) (s : Fin m) :
    let z := corner b c e j
    b.repr ((normalized b c e j).symm (c s)) k =
      conjugated b c e j k z.1 s / conjugated b c e j j z.1 z.2 := by
  intro z
  apply (eq_div_iff (corner_ne b c e j)).mpr
  have h : (normalized b c e j).symm (c s) = ((weight b c e j)⁻¹ : Fˣ).val • e.symm (c s) :=
    map_smul e.symm _ _
  rw [h,map_smul,Finsupp.smul_apply,smul_eq_mul,rank_one,rank_one]
  change _ * ((weight b c e j : F) * _) = _
  rw [Units.val_inv_eq_inv_val, mul_comm ((weight b c e j : F)⁻¹),mul_assoc,← mul_assoc
    ((weight b c e j : F)⁻¹),inv_mul_cancel₀ (weight b c e j).ne_zero,one_mul]

end GI.LogSquared.Coordinates.FrameScale
end
