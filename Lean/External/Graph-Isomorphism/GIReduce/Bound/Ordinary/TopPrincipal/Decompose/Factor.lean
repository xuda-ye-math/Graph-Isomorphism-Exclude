module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Group.Commute.Units

@[expose] public section

/-!
# Splitting a unit that normalizes a matrix algebra

After realizing the conjugation on the smaller algebra by an internal
unit, its quotient from the original unit lies in the relative centralizer.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    {A B : Subalgebra F (End F U)} {m n : ℕ}

private theorem inner_unit (hA : End F (Fin m → F) ≃ₐ[F] A) (e : A ≃ₐ[F] A) :
    ∃ a : Aˣ, ∀ x : A, e x = a.val * x * a.inv := by
  obtain ⟨L,hL⟩ := ((hA.trans e).trans hA.symm).eq_linearEquivConjAlgEquiv
  refine ⟨Units.map hA.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv L),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := hA.surjective x
  have hy := DFunLike.congr_fun hL y
  change hA.symm (e (hA y)) = L.toLinearMap * y * L.symm.toLinearMap at hy
  change e (hA y) = hA L.toLinearMap * hA y * hA L.symm.toLinearMap
  rw [← map_mul,← map_mul,← hy,hA.apply_symm_apply]

private theorem conjugator [Module.Finite F U] (hA : End F (Fin m → F) ≃ₐ[F] A)
    (b : Bˣ) (hb : ∀ x ∈ A, b.val.val * x * b.inv.val ∈ A) :
    ∃ a : Aˣ, ∀ x ∈ A, b.val.val * x * b.inv.val = a.val.val * x * a.inv.val := by
  let u := LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map B.val.toMonoidHom b)
  let c := LinearEquiv.conjAlgEquiv F u
  let t := (c.toAlgHom.comp A.val).codRestrict A (fun x => hb _ x.property)
  have hi : Function.Injective t := fun x y h =>
    Subtype.ext (c.injective (congrArg Subtype.val h))
  have hs : Function.Surjective t := (LinearMap.injective_iff_surjective
    (f := t.toLinearMap)).mp hi
  obtain ⟨a,ha⟩ := inner_unit hA (AlgEquiv.ofBijective t ⟨hi,hs⟩)
  exact ⟨a,fun x hx => congrArg Subtype.val (ha ⟨x,hx⟩)⟩

private theorem lift_unit (f : End F (Fin n → F) →ₐ[F] End F U) (hi : Function.Injective f)
    (u : (End F U)ˣ) (hu : u.val ∈ f.range) (hv : u.inv ∈ f.range) :
    ∃ L : (Fin n → F) ≃ₗ[F] (Fin n → F), f L.toLinearMap = u.val := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  change f x = u.val at hx
  change f y = u.inv at hy
  have hxy : x * y = 1 := hi (by rw [map_mul,hx,hy,map_one,u.val_inv])
  have hyx : y * x = 1 := hi (by rw [map_mul,hy,hx,map_one,u.inv_val])
  exact ⟨LinearEquiv.ofLinearMap x y hxy hyx,hx⟩

theorem factor [Module.Finite F U] (hA : End F (Fin m → F) ≃ₐ[F] A)
    (hAB : A ≤ B) (f : End F (Fin n → F) →ₐ[F] End F U)
    (hi : Function.Injective f) (hr : f.range = B ⊓ Subalgebra.centralizer F (A : Set (End F U)))
    (b : Bˣ) (hb : ∀ x ∈ A, b.val.val * x * b.inv.val ∈ A) :
    ∃ a : Aˣ, ∃ L : (Fin n → F) ≃ₗ[F] (Fin n → F), b.val.val = a.val.val * f L.toLinearMap := by
  obtain ⟨a,ha⟩ := conjugator hA b hb
  let u := Units.map A.val.toMonoidHom a
  let v := Units.map B.val.toMonoidHom b
  let t := u⁻¹ * v
  have hc : ∀ x ∈ A, Commute x t.val := by
    intro x hx
    have h : v.val * x * v.inv = u.val * x * u.inv := ha x hx
    have e := congrArg (fun y => u.inv * y * v.val) h
    simp only [mul_assoc,Units.inv_val,mul_one] at e
    change x * (u.inv * v.val) = u.inv * v.val * x
    rw [mul_assoc,e,← mul_assoc u.inv u.val,Units.inv_val,one_mul]
  have ht : t.val ∈ f.range := by
    rw [hr]
    exact ⟨B.mul_mem (hAB a.inv.property) b.val.property,fun x hx => hc x hx⟩
  have ht' : t.inv ∈ f.range := by
    rw [hr]
    exact ⟨B.mul_mem b.inv.property (hAB a.val.property),fun x hx => (hc x hx).units_inv_right⟩
  obtain ⟨L,hL⟩ := lift_unit f hi t ht ht'
  refine ⟨a,L,?_⟩
  rw [hL]
  change v.val = u.val * (u.inv * v.val)
  rw [← mul_assoc,Units.val_inv,one_mul]

end GI.Vector.Coordinates.Decompose
