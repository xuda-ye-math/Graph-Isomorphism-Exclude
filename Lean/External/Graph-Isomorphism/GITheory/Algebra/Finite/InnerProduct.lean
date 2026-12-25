module

public import GITheory.Algebra.Finite.InnerLabels

@[expose] public section

/-!
# Lifting inner commutators across products and ring equivalences

The coordinate idempotents force automorphisms in the label kernel to
preserve each factor. A family of implementing units then forms a single
unit in the product, including for an empty family of blocks.
-/

namespace GI.FiniteAlgebra

variable {A B : Type*} [Ring A] [Ring B]

theorem FixesLabels.symm {e : A ≃+* A} (he : FixesLabels e) : FixesLabels e.symm := by
  intro b hb hc
  apply e.injective
  rw [e.apply_symm_apply, he b hb hc]

theorem FixesLabels.changeRing {e : A ≃+* A} (he : FixesLabels e) (a : A ≃+* B) :
    FixesLabels ((a.symm.trans e).trans a) := by
  intro b hb hc
  change a (e (a.symm b)) = b
  rw [he _ (hb.map _) (map_central _ hc), a.apply_symm_apply]

theorem inner_pullback (a : A ≃+* B) (e f : A ≃+* A)
    (h : ∃ u : Bˣ, ∀ b,
      ((a.symm.trans e).trans a) (((a.symm.trans f).trans a)
        (((a.symm.trans e).trans a).symm (((a.symm.trans f).trans a).symm b))) =
        (u : B) * b * (↑u⁻¹ : B)) :
    ∃ u : Aˣ, ∀ x, e (f (e.symm (f.symm x))) = (u : A) * x * (↑u⁻¹ : A) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨Units.map a.symm.toMonoidHom u, fun x => ?_⟩
  have hx := congrArg a.symm (hu (a x))
  simp only [RingEquiv.trans_apply, RingEquiv.symm_trans_apply, RingEquiv.symm_symm,
    RingEquiv.symm_apply_apply, map_mul] at hx
  exact hx

namespace InnerProduct

variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]

def projection (i : ι) : ∀ j, R j := Pi.single i 1

theorem projection_idem (i : ι) : IsIdempotentElem (projection (R := R) i) := by
  rw [IsIdempotentElem, projection, ← Pi.single_mul, one_mul]

theorem projection_mul (i : ι) (x : ∀ j, R j) : projection i * x = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [projection]
  · simp [projection, h]

theorem projection_central (i : ι) (x : ∀ j, R j) : projection i * x = x * projection i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [projection]
  · simp [projection, h]

variable (e f : (∀ i, R i) ≃+* (∀ i, R i)) (he : FixesLabels e) (hf : FixesLabels f)

include he in
theorem at_single (i : ι) (x : ∀ j, R j) : e (Pi.single i (x i)) i = e x i := by
  rw [← projection_mul, map_mul, he _ (projection_idem i) (projection_central i), projection_mul,
    Pi.single_eq_same]

def component (he : FixesLabels e) (i : ι) : R i ≃+* R i where
  toFun y := e (Pi.single i y) i
  invFun y := e.symm (Pi.single i y) i
  left_inv y := by dsimp only; rw [at_single e.symm he.symm, e.symm_apply_apply, Pi.single_eq_same]
  right_inv y := by dsimp only; rw [at_single e he, e.apply_symm_apply, Pi.single_eq_same]
  map_mul' x y := by rw [Pi.single_mul, map_mul, Pi.mul_apply]
  map_add' x y := by rw [Pi.single_add, map_add, Pi.add_apply]

theorem component_apply (he : FixesLabels e) (i : ι) (x : ∀ j, R j) :
    component e he i (x i) = e x i := at_single e he i x

theorem component_symm (he : FixesLabels e) (i : ι) (x : ∀ j, R j) :
    (component e he i).symm (x i) = e.symm x i := at_single e.symm he.symm i x

include he hf in
theorem combine
    (h : ∀ i, ∀ a b : R i ≃+* R i, ∃ u : (R i)ˣ,
      ∀ x, a (b (a.symm (b.symm x))) = (u : R i) * x * (↑u⁻¹ : R i)) :
    ∃ u : (∀ i, R i)ˣ, ∀ x,
      e (f (e.symm (f.symm x))) = (u : ∀ i, R i) * x * (↑u⁻¹ : ∀ i, R i) := by
  choose v hv using fun i => h i (component e he i) (component f hf i)
  let u : (∀ i, R i)ˣ :=
    ⟨fun i => v i,fun i => ↑(v i)⁻¹,funext (fun i => (v i).mul_inv),funext (fun i => (v i).inv_mul)⟩
  refine ⟨u, fun x => ?_⟩
  funext i
  have hi := hv i (x i)
  rw [component_symm, component_symm, component_apply, component_apply] at hi
  exact hi

end InnerProduct
end GI.FiniteAlgebra
