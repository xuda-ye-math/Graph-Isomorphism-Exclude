module

public import GITheory.Vector.Homogeneous.Quartic.Growth.Separation.Weights
public import GITheory.Vector.Homogeneous.Quartic.Scalar.Index

@[expose] public section

/-!
# Bounding the central quotient of a grown layer

Pass to the faithful image and use the actual center to label the
cosets. The operator test is needed only on the algebra of the old
scalar subgroup. There is no homogeneity assumption on the new center.
-/

namespace GI.Quartic

open Module Subgroup GI.FiniteAlgebra.Solvable

variable {K F U : Type} [Group K] [Field F] [AddCommGroup U] [Module F U]
    [Finite U] [Nontrivial U]

theorem center_layer_card (σ : K →* (U ≃ₗ[F] U)) (hf : Function.Injective σ) (A : Subgroup K)
    (h : ∀ f ∈ Algebra.adjoin F ((fun x => (σ x).toLinearMap) '' (A : Set K)),
      f ≠ 0 → Function.Injective f)
    (E : Subgroup K) (hle : A ≤ E) (hc : A ≤ centralizer (E : Set K)) (hb : ⁅E,E⁆ ≤ A) :
    (E ⊓ centralizer (E : Set K) : Subgroup K).relIndex E ≤ (finrank F U)^2 := by
  let Z := E ⊓ centralizer (E : Set K)
  have L := Scalar.layer σ hf Z E inf_le_left inf_le_right
    (hb.trans (le_inf hle hc)) le_rfl
  have ca : A ≤ commuteWith σ.rangeRestrict E := by
    rw [Scalar.centralizer_eq σ hf]
    exact hc
  have br : ⁅E.map σ.rangeRestrict,E.map σ.rangeRestrict⁆ ≤ A.map σ.rangeRestrict := by
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono hb
  refine L.relIndex.symm.le.trans
    (Separation.degree ?_ (commuteWith_image ca) br L.center_image)
  intro x hx y hy hxy
  exact h _ ((Scalar.algebra σ A).sub_mem (Scalar.contains σ A x hx)
    (Scalar.contains σ A y hy)) (sub_ne_zero.mpr (GI.Linear.op_injective.ne hxy))

end GI.Quartic
