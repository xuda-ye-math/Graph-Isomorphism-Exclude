module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-!
# Local changes of coordinates

Two embedded full matrix algebras with the same image are identified
by a linear change of coordinates. Its action on the algebra determines
this change up to a unit scalar.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F U W B : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [Ring B] [Algebra F B]

theorem inner (a : End F U →ₐ[F] B) (b : End F W →ₐ[F] B)
    (ha : Function.Injective a) (hb : Function.Injective b) (h : a.range = b.range) :
    ∃ L : U ≃ₗ[F] W, ∀ A, b (LinearEquiv.conjAlgEquiv F L A) = a A := by
  let e := (AlgEquiv.ofInjective a ha).trans (Subalgebra.equivOfEq _ _ h)
  let d := AlgEquiv.ofInjective b hb
  obtain ⟨L,hL⟩ := (e.trans d.symm).eq_linearEquivConjAlgEquiv
  refine ⟨L,fun A => ?_⟩
  rw [← hL,AlgEquiv.trans_apply]
  exact congrArg Subtype.val (d.apply_symm_apply (e A))

theorem scalar (L M : U ≃ₗ[F] W)
    (h : ∀ A, LinearEquiv.conjAlgEquiv F L A = LinearEquiv.conjAlgEquiv F M A) :
    ∃ c : Fˣ, ∀ x, L x = (c : F) • M x := by
  by_cases hs : Subsingleton W
  · exact ⟨1,fun _ => hs.elim _ _⟩
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F (L.symm.map_ne_zero_iff.mpr hw)
  have he (x : U) : L x = d (M.symm w) • M x := by
    have hx := LinearMap.congr_fun (h (d.smulRight x)) w
    change L (d (L.symm w) • x) = M (d (M.symm w) • x) at hx
    rw [hd,one_smul,map_smul] at hx
    exact hx
  have hn : d (M.symm w) ≠ 0 := by
    intro h0
    have hw' := he (L.symm w)
    rw [L.apply_symm_apply,h0,zero_smul] at hw'
    exact hw hw'
  exact ⟨Units.mk0 _ hn,he⟩

end GI.Vector.Coordinates.Decompose
