module

public import GITheory.Auxiliary.Radical.Bimodule
public import GITheory.Auxiliary.Residue.Support

@[expose] public section

/-!
# Two one-sided separation arguments

To detect an input r, send it to a nonzero coefficient c by a left
module map. A faithful right module has some x with xc nonzero.
Sending xc back to the regular module gives a single matrix entry
that still detects r. This avoids any splitting field assumption.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra

variable {F C D V : Type*} [Field F] [Ring C] [Ring D] [Algebra F C] [Algebra F D]
    [AddCommGroup V] [Module F V]

variable {P Q : Type*} [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]

namespace Actions

variable (A : Actions F C D V)
    (ρ : Cᵐᵒᵖ →ₐ[F] End F P) (σ : Dᵐᵒᵖ →ₐ[F] End F Q)

theorem toRegular [IsSemisimpleRing C] (f : C →ₐ[F] End F V) {x : V} (hx : x ≠ 0) :
    ∃ l : V →ₗ[F] C, l x ≠ 0 ∧ ∀ c y, l (f c y) = c*l y := by
  let := Module.compHom V f.toRingHom
  have : IsScalarTower F C V := IsScalarTower.of_algebraMap_smul fun a z => by
    change f (algebraMap F C a) z = a • z
    rw [f.commutes]
    rfl
  obtain ⟨l,hl⟩ := Residue.Parts.separate (R := C) hx
  exact ⟨l.restrictScalars F,hl,fun c y => l.map_smul c y⟩

theorem detect (h : Function.Injective ρ) {c : C} (hc : c ≠ 0) :
    ∃ x, ρ (op c) x ≠ 0 := by
  by_contra! hn
  have e : ρ (op c) = ρ 0 := by rw [map_zero]; exact LinearMap.ext hn
  exact hc (op_injective (h e))

theorem first [IsSemisimpleRing C] (h : Function.Injective ρ) {r : V} (hr : r ≠ 0) :
    ∃ (l : P →ₗ[F] C) (x : P), A.left (l x) r ≠ 0 ∧
      ∀ c y, l (ρ (op c) y) = l y*c := by
  obtain ⟨t,ht,ht'⟩ := toRegular A.left hr
  obtain ⟨x,hx⟩ := detect ρ h ht
  obtain ⟨u,hu,hu'⟩ := toRegular ρ hx
  let l := (opLinearEquiv F).symm.toLinearMap.comp u
  refine ⟨l,x,?_,fun c y => congrArg unop (hu' (op c) y)⟩
  intro he
  have hh : l x*t r = 0 := by rw [← ht',he,map_zero]
  exact hu (unop_injective ((congrArg unop (hu' (op (t r)) x)).trans hh))

theorem last [IsSemisimpleRing D] (h : Function.Injective σ) {r : V} (hr : r ≠ 0) :
    ∃ l : V →ₗ[F] Q, l r ≠ 0 ∧ ∀ d v, l (A.post d v) = σ (op d) (l v) := by
  obtain ⟨t,ht,ht'⟩ := toRegular A.right hr
  obtain ⟨y,hy⟩ := detect σ h (show (t r).unop ≠ 0 from fun e => ht (unop_injective e))
  let l := ((LinearMap.applyₗ (R := F) (M₂ := Q) y).comp σ.toLinearMap).comp t
  refine ⟨l,hy,fun d v => ?_⟩
  change σ (t (A.right (op d) v)) y = σ (op d) (σ (t v) y)
  rw [ht',map_mul]
  rfl

end Actions

end GI.Auxiliary.Radical
