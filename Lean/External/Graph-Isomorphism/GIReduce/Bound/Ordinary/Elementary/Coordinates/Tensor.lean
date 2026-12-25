module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Family
public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum

@[expose] public section

/-!
# Tensor products preserve separating families of projections

The direct sum of a separating family is injective. Tensor these
injections and distribute the direct sums to obtain a separating
family on the product, indexed by choices of one label per slot.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module PiTensorProduct DirectSum
open scoped TensorProduct

variable {F X : Type} [Field F] {V W : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

theorem map_injective (q : ∀ i, V i →ₗ[F] W i) (h : ∀ i, Function.Injective (q i)) :
    Function.Injective (PiTensorProduct.map q) := by
  choose f hf using fun i => (q i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h i))
  have he : PiTensorProduct.map f ∘ₗ PiTensorProduct.map q = .id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hf,PiTensorProduct.map_id]
  exact Function.LeftInverse.injective (f := PiTensorProduct.map q)
    (g := PiTensorProduct.map f) fun x => LinearMap.congr_fun he x

theorem map_surjective (q : ∀ i, V i →ₗ[F] W i) (h : ∀ i, Function.Surjective (q i)) :
    Function.Surjective (PiTensorProduct.map q) := by
  choose f hf using fun i => (q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (h i))
  have he : PiTensorProduct.map q ∘ₗ PiTensorProduct.map f = .id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hf,PiTensorProduct.map_id]
  exact fun w => ⟨PiTensorProduct.map f w,LinearMap.congr_fun he w⟩

structure Pieces (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  I : Type
  [finite : Fintype I]
  W : I → Type
  [add : ∀ i, AddCommGroup (W i)]
  [module : ∀ i, Module F (W i)]
  q : ∀ i, V →ₗ[F] W i
  onto : ∀ i, Function.Surjective (q i)
  joint : Function.Injective (fun v i => q i v)

attribute [instance] Pieces.finite Pieces.add Pieces.module

namespace Pieces

variable {U : Type} [AddCommGroup U] [Module F U] (B : Pieces F U)

def packet : U →ₗ[F] ⨁ i, B.W i :=
  (DirectSum.linearEquivFunOnFintype F _ B.W).symm.toLinearMap.comp (LinearMap.pi B.q)

theorem packet_apply (v : U) (i : B.I) : B.packet v i = B.q i v :=
  congrFun ((DirectSum.linearEquivFunOnFintype F _ B.W).apply_symm_apply (fun j => B.q j v)) i

theorem packet_injective : Function.Injective B.packet :=
  (DirectSum.linearEquivFunOnFintype F _ B.W).symm.injective.comp B.joint

variable (A : ∀ x, Pieces F (V x))

abbrev Label := ∀ x, (A x).I

abbrev Output (a : Label A) := ⨂[F] x, (A x).W (a x)

def project (a : Label A) : (⨂[F] x, V x) →ₗ[F] Output A a :=
  PiTensorProduct.map (fun x => (A x).q (a x))

theorem project_pure (a : Label A) (v : ∀ x, V x) :
    project A a (tprod F v) = tprod F (fun x => (A x).q (a x) (v x)) :=
  PiTensorProduct.map_tprod _ _

theorem onto_product (a : Label A) : Function.Surjective (project A a) :=
  map_surjective _ fun x => (A x).onto (a x)

variable [Fintype X]

def combined : (⨂[F] x, V x) →ₗ[F] ⨁ a : Label A, Output A a :=
  ofDirectSumEquiv.toLinearMap.comp (PiTensorProduct.map fun x => (A x).packet)

theorem combined_apply (v : ⨂[F] x, V x) (a : Label A) :
    combined A v a = project A a v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,map_smul,project_pure]
    change c • (combined A (tprod F v) a) = _
    apply congrArg (fun z => c • z)
    simp only [combined,LinearMap.comp_apply,PiTensorProduct.map_tprod,
      LinearEquiv.coe_toLinearMap,ofDirectSumEquiv_tprod_apply,packet_apply]
  | add x y hx hy => rw [map_add,map_add,← hx,← hy]; rfl

theorem joint_product : Function.Injective (fun v a => project A a v) := by
  intro x y he
  have h : combined A x = combined A y := by
    ext a
    rw [combined_apply,combined_apply]
    exact congrFun he a
  exact map_injective _ (fun x => (A x).packet_injective) (ofDirectSumEquiv.injective h)

end Pieces
end GI.Vector.Coordinates
