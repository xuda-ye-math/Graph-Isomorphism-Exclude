module

public import GITheory.Auxiliary.Radical.Detection

@[expose] public section

/-!
# Bimodule maps into rectangular matrices separate points

The argument works for arbitrary faithful right modules on the two
sides. It also covers the square case used by the spatial test.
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

def forms : Submodule F (V →ₗ[F] P →ₗ[F] Q) where
  carrier := {φ | (∀ c v x, φ (A.left c v) x = φ v (ρ (op c) x)) ∧
    (∀ d v x, φ (A.post d v) x = σ (op d) (φ v x))}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ _ => (map_zero _).symm⟩
  add_mem' := by
    rintro φ ψ ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro c v x
      simp only [LinearMap.add_apply,hf,hg]
    · intro d v x
      simp only [LinearMap.add_apply,hf',hg',map_add]
  smul_mem' := by
    rintro a φ ⟨hf,hf'⟩
    constructor
    · intro c v x
      simp only [LinearMap.smul_apply,hf]
    · intro d v x
      simp only [LinearMap.smul_apply,hf',map_smul]

def test (l : P →ₗ[F] C) (t : V →ₗ[F] Q) : V →ₗ[F] P →ₗ[F] Q :=
  (LinearMap.llcomp F _ _ _ t).comp (A.left.toLinearMap.comp l).flip

theorem test_apply (l : P →ₗ[F] C) (t : V →ₗ[F] Q) (r : V) (x : P) :
    A.test l t r x = t (A.left (l x) r) := rfl

theorem separate [IsSemisimpleRing C] [IsSemisimpleRing D]
    (hρ : Function.Injective ρ) (hσ : Function.Injective σ) {v : V} (hv : v ≠ 0) :
    ∃ φ ∈ A.forms ρ σ, φ v ≠ 0 := by
  obtain ⟨l,x,hx,hl⟩ := A.first ρ hρ hv
  obtain ⟨t,ht,ht'⟩ := A.last σ hσ hx
  refine ⟨A.test l t,⟨?_,?_⟩,fun e => ht (LinearMap.congr_fun e x)⟩
  · intro c r y
    rw [test_apply,test_apply,hl,A.left_mul]
  · intro d r y
    rw [test_apply,test_apply,A.mixed,ht']

theorem ext [IsSemisimpleRing C] [IsSemisimpleRing D]
    (hρ : Function.Injective ρ) (hσ : Function.Injective σ) {x y : V}
    (h : ∀ φ ∈ A.forms ρ σ, φ x = φ y) : x = y := by
  by_contra hn
  obtain ⟨φ,hφ,he⟩ := A.separate ρ σ hρ hσ (sub_ne_zero.mpr hn)
  exact he (by rw [map_sub,h φ hφ,sub_self])

end Actions

end GI.Auxiliary.Radical
