module

public import GITheory.Auxiliary.Residue.Prescription

@[expose] public section

/-!
# Exactness of the first spatial test

An implementation is right multiplication by a unit, recovered
at the identity. The two double commutants then recover both
coefficient tests, including the order of the shifted inverse.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable {C : Subalgebra F M} {a : Mˣ} {f : End F M}

theorem multiplier (h : obeys C a f) (x : M) : f x = x*f 1 := by
  have he := h _ (contains C x) 1
  rw [rotate.left] at he
  change f (x*1) = _ at he
  rwa [mul_one] at he

theorem as_unit (hf : Function.Bijective f) (h : obeys C a f) :
    ∃ z : Mˣ, f = LinearMap.mulRight F z.val := by
  obtain ⟨y,hy⟩ := hf.surjective 1
  have hy' : y*f 1 = 1 := (multiplier h y).symm.trans hy
  have he : f 1*y = 1 := by
    apply hf.injective
    rw [multiplier h (f 1*y),mul_assoc,hy',mul_one]
  exact ⟨⟨_,_,he,hy'⟩,LinearMap.ext (multiplier h)⟩

theorem isMultiplier (z : Mˣ) : Function.Bijective (LinearMap.mulRight F z.val) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x => x*(z⁻¹).val,fun x => show x*z.val*(z⁻¹).val = x by
      rw [mul_assoc,Units.mul_inv,mul_one],
    fun x => show x*(z⁻¹).val*z.val = x by rw [mul_assoc,Units.inv_mul,mul_one]⟩

theorem test_iff [IsSemisimpleRing C] (z : Mˣ) :
    obeys C a (LinearMap.mulRight F z.val) ↔ (z*a⁻¹).val ∈ C := by
  rw [← right_iff]
  constructor
  · intro h t ht
    ext x
    have hh : t x*z.val = t (x*z.val*(a⁻¹).val)*a.val := h t ht x
    change t (x*(z.val*(a⁻¹).val)) = t x*(z.val*(a⁻¹).val)
    rw [← mul_assoc,← mul_assoc,hh,mul_assoc _ a.val,Units.mul_inv,mul_one]
  · intro h t ht x
    have hh : t (x*(z.val*(a⁻¹).val)) = t x*(z.val*(a⁻¹).val) :=
      LinearMap.congr_fun (h t ht) x
    change t x*z.val = t (x*z.val*(a⁻¹).val)*a.val
    rw [mul_assoc x,hh,mul_assoc,mul_assoc,Units.inv_mul,mul_one]

variable [Finite M] [IsSemisimpleRing E.coeff] [IsSemisimpleRing B.coeff]

theorem pair (g : G × H) (z : Mˣ) :
    (E.rule B u).Implements g (LinearMap.mulRight F z.val) ↔
      E.allows g.1 z ∧ B.allows g.2 (z*u⁻¹) := by
  rw [implements,and_iff_right (isMultiplier _),test_iff,test_iff,mul_inv_rev,← mul_assoc]
  rfl

theorem spatial_iff (g : G × H) : (E.rule B u).spatial g ↔ E.equation B u g := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨hf,ht,_⟩ := (E.implements B u g t).mp h
    obtain ⟨z,rfl⟩ := as_unit hf ht
    exact ⟨z,(E.pair B u g z).mp h⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,(E.pair B u g z).mpr hz⟩

end Family

end GI.Auxiliary.Residue
