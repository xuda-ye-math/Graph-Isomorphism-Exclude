module
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.SimpleRing.Congr

public import GITheory.Vector.Affine.Principal.LayerRadical

@[expose] public section

/-!
# Simplicity from a field center

In the finite Wedderburn product, a coordinate idempotent is a nonzero
central element. If every such element has a right inverse, the product
has just that one factor.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

theorem simple_of_central_units {R : Type*} [Ring R] [Nontrivial R] [IsSemisimpleRing R]
    (h : ∀ x : R, (∀ y, y*x = x*y) → x ≠ 0 → ∃ z, x*z = 1) : IsSimpleRing R := by
  classical
  obtain ⟨n,D,d,hD,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  let A (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (e.injective.ne (one_ne_zero : (1 : R) ≠ 0))
  let a : ∀ j, A j := Pi.single i 1
  have ha : a i = 1 := Pi.single_eq_same i _
  let x := e.symm a
  have hx : e x = a := e.apply_symm_apply _
  have hc (y : R) : y*x = x*y := by
    apply e.injective
    rw [map_mul,map_mul,hx]
    funext j
    change e y j * a j = a j * e y j
    by_cases hj : j = i
    · subst j
      rw [ha,mul_one,one_mul]
    · rw [show a j = 0 from Pi.single_eq_of_ne hj _,mul_zero,zero_mul]
  have hn : x ≠ 0 := by
    intro hz
    have h0 : a i = 0 := by rw [← hx,hz,map_zero]; rfl
    exact one_ne_zero (ha.symm.trans h0)
  obtain ⟨z,hz⟩ := h x hc hn
  have hy (j : Fin n) : j = i := by
    by_contra hj
    have h₁ := congrFun (congrArg e hz) j
    rw [map_mul,hx,map_one,Pi.mul_apply,show a j = 0 from Pi.single_eq_of_ne hj _,zero_mul] at h₁
    exact zero_ne_one h₁
  let f := Pi.evalRingHom A i
  have hf : Function.Bijective f := by
    refine ⟨fun z w he => funext (fun j => ?_),fun y => ⟨Pi.single i y,Pi.single_eq_same i y⟩⟩
    rw [hy j]
    exact he
  let t := (RingEquiv.ofBijective f hf).symm.trans e.symm
  exact IsSimpleRing.of_surjective t.toRingHom inferInstance t.surjective

theorem layer_simple [Nontrivial V] (he : IsField (ρ.intertwiners ⊤))
    (J : Subgroup G) [IsSemisimpleRing (ρ.layerAlgebra J)]
    (hc : ρ.layerCenter J = ρ.intertwiners ⊤) : IsSimpleRing (ρ.layerAlgebra J) := by
  apply simple_of_central_units
  intro x hx hn
  have hm : x.val ∈ ρ.intertwiners ⊤ := by
    rw [← hc]
    exact (ρ.layer_center_iff _ _).mpr ⟨x.property,fun y hy =>
      congrArg Subtype.val (hx ⟨y,hy⟩)⟩
  have hne : (⟨x.val,hm⟩ : ρ.intertwiners ⊤) ≠ 0 :=
    fun h => hn (Subtype.ext (congrArg (fun a : ρ.intertwiners ⊤ => a.val) h))
  obtain ⟨y,hy⟩ := he.mul_inv_cancel hne
  exact ⟨⟨y.val,ρ.layer_contains J y.property⟩,Subtype.ext (congrArg (fun a : ρ.intertwiners ⊤ => a.val) hy)⟩

end GI.FiniteAlgebra.LinearRight
