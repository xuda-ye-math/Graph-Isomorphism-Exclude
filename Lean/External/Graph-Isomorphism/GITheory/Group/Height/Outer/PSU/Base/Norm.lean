module

public import GITheory.Group.Height.Outer.PSU.Base.Field
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

/-!
# Surjectivity of the unitary norm

The ratio by the conjugate has kernel the fixed units and image the
norm-one units. Counting both homomorphisms on the same finite group
shows that every fixed unit is a norm.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Hermitian

variable (F : Type*) [Field F] [StarRing F]

def starUnit : Fˣ →* Fˣ := Units.map (starRingEnd F).toMonoidHom

def normUnit : Fˣ →* Fˣ := starUnit F * MonoidHom.id _

def ratioUnit : Fˣ →* Fˣ := MonoidHom.id _ / starUnit F

variable {F} {z : F}

theorem normUnit_apply (a : Fˣ) : (normUnit F a : F) = star (a : F) * a := rfl

theorem ratioUnit_apply (a : Fˣ) : (ratioUnit F a : F) = (a : F) / star (a : F) := by
  change (a : F) * ↑((starUnit F a)⁻¹) = _
  rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
  rfl

theorem mem_norm_ker (a : Fˣ) : a ∈ (normUnit F).ker ↔ star (a : F) * a = 1 :=
  ⟨fun h => congrArg Units.val (MonoidHom.mem_ker.mp h),
    fun h => MonoidHom.mem_ker.mpr (Units.ext h)⟩

theorem mem_ratio_ker (a : Fˣ) : a ∈ (ratioUnit F).ker ↔ star (a : F) = a := by
  change a / starUnit F a = 1 ↔ _
  rw [div_eq_one]
  exact ⟨fun h => congrArg Units.val h.symm,fun h => Units.ext h.symm⟩

theorem ratio_range (hz : star z ≠ z) : (ratioUnit F).range = (normUnit F).ker := by
  ext a
  rw [mem_norm_ker]
  constructor
  · rintro ⟨u,rfl⟩
    rw [ratioUnit_apply,star_div₀,star_star,div_mul_div_comm,mul_comm,
      div_self (mul_ne_zero u.ne_zero (star_ne_zero.mpr u.ne_zero))]
  intro ha
  obtain ⟨x,hx,he⟩ := hilbert90 hz a ha
  refine ⟨Units.mk0 x hx,Units.ext ?_⟩
  rw [ratioUnit_apply]
  exact he

theorem norm_range [Finite F] (hz : star z ≠ z) :
    (normUnit F).range = (ratioUnit F).ker := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨u,rfl⟩
    rw [mem_ratio_ker,normUnit_apply,star_mul,star_star]
  have h := (ratioUnit F).ker.card_mul_index
  have h' := (normUnit F).ker.index_mul_card
  rw [Subgroup.index_ker,ratio_range hz] at h
  rw [Subgroup.index_ker] at h'
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.trans h'.symm)).le

theorem norm_surj [Finite F] (hz : star z ≠ z) (x : F) (hx : star x = x) :
    ∃ a : F, star a * a = x := by
  by_cases h : x = 0
  · exact ⟨0,by rw [h,mul_zero]⟩
  have hm : Units.mk0 x h ∈ (normUnit F).range := by
    rw [norm_range hz,mem_ratio_ker]
    exact hx
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,congrArg Units.val ha⟩

end GI.Height.OuterBudget.Unitary
