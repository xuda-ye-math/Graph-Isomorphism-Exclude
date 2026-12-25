module

public import GIReduce.Bound.Height.Assemble

@[expose] public section

/-!
# Transporting assembled subgroups under the full ambient group

Conjugation carries each local factor onto the factor with the
transported slot number. An isomorphism-invariant family of local
subgroups therefore gives a normal subgroup of the ambient cover.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j)

def slotIso (g : j.cover.group) (i : Fin F.m) : F.Part i ≃* F.Part (F.slots g i) where
  toFun x := ⟨_,F.conjugate_part g i x.property⟩
  invFun y := ⟨j.cover.project g⁻¹ * y.val * (j.cover.project g⁻¹)⁻¹,by
    have h := F.conjugate_part g⁻¹ (F.slots g i) y.property
    rw [map_inv F.slots,show (F.slots g)⁻¹ (F.slots g i) = i from (F.slots g).symm_apply_apply _] at h
    exact h⟩
  left_inv x := by
    apply Subtype.ext
    change j.cover.project g⁻¹ * (j.cover.project g * x.val * (j.cover.project g)⁻¹) *
      (j.cover.project g⁻¹)⁻¹ = x.val
    rw [map_inv,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  right_inv y := by
    apply Subtype.ext
    change j.cover.project g * (j.cover.project g⁻¹ * y.val * (j.cover.project g⁻¹)⁻¹) *
      (j.cover.project g)⁻¹ = y.val
    rw [map_inv,inv_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  map_mul' x y := Subtype.ext ((MulAut.conj (j.cover.project g)).map_mul x.val y.val)

theorem slotIso_local (g : j.cover.group) (i : Fin F.m) (k : F.kernel) :
    F.localMap (F.slots g i) (MulAut.conjNormal g k) = F.slotIso g i (F.localMap i k) :=
  Subtype.ext (F.conjugate g k _ (MulAut.conjNormal_apply _ _) i)

def Stable (A : ∀ i, Subgroup (F.Part i)) : Prop :=
  ∀ g i, (A i).map (F.slotIso g i).toMonoidHom = A (F.slots g i)

variable (A : ∀ i, Subgroup (F.Part i))

def bundle : Subgroup j.cover.group := (F.family A).map F.kernel.subtype

theorem bundle_inside : F.bundle A ≤ F.kernel := map_subtype_le _

theorem bundle_full : j.cover.denominator ≤ F.bundle A := by
  intro x hx
  have h : (⟨x,F.full hx⟩ : F.kernel) ∈ F.project.ker := j.cover.ker_project.ge hx
  exact ⟨_,F.family_full A h,rfl⟩

theorem bundle_iff (x : F.kernel) : x.val ∈ F.bundle A ↔ ∀ i, F.localMap i x ∈ A i :=
  (Subgroup.mem_map_iff_mem F.kernel.subtype_injective).trans (F.family_iff A x)

theorem bundle_normal (hA : F.Stable A) : (F.bundle A).Normal where
  conj_mem := by
    rintro _ ⟨k,hk,rfl⟩ g
    change (MulAut.conjNormal g k : F.kernel).val ∈ F.bundle A
    apply (F.bundle_iff A _).mpr
    intro l
    obtain ⟨i,rfl⟩ := (F.slots g).surjective l
    rw [F.slotIso_local,← hA]
    exact mem_map_of_mem _ ((F.family_iff A k).mp hk i)

theorem stable_terminal : F.Stable (fun i => terminal (F.Part i)) :=
  fun g i => terminal_equiv (F.slotIso g i)

theorem stable_part (b : Option Bool) : F.Stable (fun i => part (F.Part i) b) :=
  fun g i => part_equiv (F.slotIso g i) b

theorem stable_residual (k : ℕ) : F.Stable (fun i => residual k (F.Part i)) :=
  fun g i => residual.map (F.slotIso g i).toMonoidHom (F.slotIso g i).surjective k

end GI.Faithful.Ordinary.Frame

