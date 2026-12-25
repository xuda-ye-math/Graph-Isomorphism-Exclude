module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Radical

@[expose] public section

/-!
# Right identities of left ideals

A finite semisimple algebra supplies a right identity for every left
ideal. These identities are specified by linear equations. Matching
two ideals by a right unit amounts to matching their chosen generators
by that unit and one independent left unit.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {C : Type*} [Ring C]

structure PresentsIdeal (I : Ideal C) (e : C) : Prop where
  mem : e ∈ I
  fixed : ∀ r ∈ I, r * e = r

namespace PresentsIdeal

theorem exists_of_semisimple [IsSemisimpleRing C] (I : Ideal C) :
    ∃ e, PresentsIdeal I e := by
  obtain ⟨J,h⟩ := exists_isCompl I
  let p := I.projection J h
  refine ⟨p 1, Submodule.projection_apply_mem h _, fun r hr => ?_⟩
  change r • p 1 = _
  rw [← map_smul,smul_eq_mul,mul_one]
  exact Submodule.projection_apply_of_mem_left h hr

theorem zero : PresentsIdeal (⊥ : Ideal C) 0 := by
  refine ⟨zero_mem _, fun r hr => ?_⟩
  rw [Ideal.mem_bot] at hr
  rw [hr,mul_zero]

variable {I J : Ideal C} {e f : C} (he : PresentsIdeal I e) (hf : PresentsIdeal J f)

include he

theorem idem : e * e = e := he.fixed _ he.mem

theorem mem_iff (r : C) : r ∈ I ↔ r * e = r :=
  ⟨he.fixed r, fun h => h ▸ I.mul_mem_left r he.mem⟩

include hf

theorem carry_of_mul {s : Cˣ} {t u : C} (h : t * e * s.val = f)
    (k : u * f * (s⁻¹).val = e) (a : C) : a ∈ I ↔ a * s.val ∈ J := by
  constructor
  · intro ha
    have m : e * s.val ∈ J := by
      rw [← k,mul_assoc,Units.inv_mul,mul_one]
      exact J.mul_mem_left _ hf.mem
    have r := J.mul_mem_left a m
    rwa [← mul_assoc,he.fixed _ ha] at r
  intro ha
  have m : f * (s⁻¹).val ∈ I := by
    rw [← h,mul_assoc,Units.mul_inv,mul_one]
    exact I.mul_mem_left _ he.mem
  have r := I.mul_mem_left (a * s.val) m
  rwa [← mul_assoc,hf.fixed _ ha,mul_assoc,Units.mul_inv,mul_one] at r

theorem change (s : Cˣ) (h : ∀ a, a ∈ I ↔ a * s.val ∈ J) :
    ∃ t : Cˣ, t.val * e * s.val = f := by
  let d := (s⁻¹).val * e * s.val
  have hd : d * d = d := by
    simp only [d,mul_assoc,Units.mul_inv_cancel_left,← mul_assoc e e,he.idem]
  have hdf : d * f = d :=
    hf.fixed _ (by rw [show d = (s⁻¹).val * (e * s.val) from mul_assoc _ _ _]
                   exact J.mul_mem_left _ ((h e).mp he.mem))
  have mem : f * (s⁻¹).val ∈ I := (h _).mpr (by rw [mul_assoc,Units.inv_mul,mul_one]; exact hf.mem)
  have hfd : f * d = f := by
    unfold d
    rw [← mul_assoc,← mul_assoc,he.fixed _ mem,mul_assoc,Units.inv_mul,mul_one]
  let b := f - d
  have sq : b * b = 0 := by
    rw [show b = f - d from rfl,sub_mul,mul_sub,mul_sub,hf.idem,hfd,hdf,hd,sub_self,sub_self,sub_self]
  let v : Cˣ := ⟨1+b,1-b,by rw [mul_sub,mul_one,add_mul,one_mul,sq,add_zero,add_sub_cancel_right],
    by rw [mul_add,mul_one,sub_mul,one_mul,sq,sub_zero,sub_add_cancel]⟩
  refine ⟨v * s⁻¹,?_⟩
  rw [Units.val_mul,mul_assoc,mul_assoc,← mul_assoc (s⁻¹).val]
  change (1 + (f - d)) * d = _
  rw [add_mul,one_mul,sub_mul,hfd,hd,add_sub_cancel]

end PresentsIdeal

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
