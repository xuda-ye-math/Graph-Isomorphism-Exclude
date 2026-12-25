module

public import GITheory.LogSquared.Classical.Extend
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Evaluation on the multiplicity space

Use the space of intertwiners itself as the multiplicity space. The
character sum supplies preimages. For injectivity we contract along
the first factor and test against all rank-one endomorphisms.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))

def copies : Submodule K (V →ₗ[K] W) where
  carrier := {T | Intertwines A B T}
  zero_mem' := fun z x => (map_zero (B z)).symm
  add_mem' := by
    intro T S hT hS z x
    rw [LinearMap.add_apply,LinearMap.add_apply,hT z,hS z,map_add]
  smul_mem' := by
    intro a T hT z x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hT z,map_smul]

noncomputable def evaluate : V ⊗[K] (copies A B) →ₗ[K] W :=
  TensorProduct.lift (copies A B).subtype.flip

omit [AddCommGroup U] in
theorem evaluate_pure (x : V) (T : copies A B) :
    evaluate A B (x ⊗ₜ[K] T) = T.val x := by
  rw [evaluate,TensorProduct.lift.tmul]
  rfl

theorem evaluation_onto [Fintype U] [Nontrivial V] (ha : D.Acts A) (hb : D.Acts B)
    (hc : (Fintype.card U : K) ≠ 0) : Function.Surjective (evaluate A B) := by
  intro y
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
  let T := f.smulRight y
  let S (z : U) : copies A B :=
    ⟨average A B (T.comp (A z).toLinearMap),D.intertwines A B ha hb _⟩
  refine ⟨(Fintype.card U : K)⁻¹ • ∑ z : U, (A z).symm x ⊗ₜ[K] S z,?_⟩
  rw [map_smul,map_sum]
  simp only [evaluate_pure,S]
  rw [D.recover A B ha hb,inv_smul_smul₀ hc]
  simp [T,hf]

noncomputable def contract (f : Dual K V) : V ⊗[K] (copies A B) →ₗ[K] (copies A B) :=
  TensorProduct.lift (f.smulRight (LinearMap.id : End K (copies A B)))

omit [AddCommGroup U] in
theorem contract_pure (f : Dual K V) (x : V) (T : copies A B) :
    contract A B f (x ⊗ₜ[K] T) = f x • T := by
  rw [contract,TensorProduct.lift.tmul]
  rfl

omit [AddCommGroup U] in
theorem recover_tensor {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (u : V ⊗[K] (copies A B)) :
    ∑ i : ι, b i ⊗ₜ[K] contract A B (b.coord i) u = u := by
  induction u with
  | tmul x T =>
    simp only [contract_pure,← smul_tmul,← sum_tmul]
    exact congrArg (fun v : V => v ⊗ₜ[K] T) (b.sum_repr x)
  | add x y hx hy =>
    simp only [map_add,tmul_add,Finset.sum_add_distrib,hx,hy]

end GI.LogSquared.Classical.Twist.Data
