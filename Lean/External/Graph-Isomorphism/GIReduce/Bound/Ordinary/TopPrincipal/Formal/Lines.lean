module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor

@[expose] public section

/-!
# One-dimensional factors in a tensor action

On marked factors the source and target of a map need only be lines.
Their permutations may be forgotten. Normalizing the entries of pure
tensors gives a comparison by a single field unit independent of the
input, including when some entries are zero.
-/

noncomputable section

namespace GI.Vector.Coordinates.TensorMotion

open PiTensorProduct
open scoped TensorProduct

variable {F H X : Type} [Field F] [Group H]
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    (M : TensorMotion F V H) (L : X → Prop) [DecidablePred L]
    (e : ∀ x, L x → V x ≃ₗ[F] F)

private def unitPart (v : ∀ x, V x) (x : X) : V x :=
  if h : L x then (e x h).symm 1 else v x

private def coefficient (v : ∀ x, V x) (x : X) : F :=
  if h : L x then e x h (v x) else 1

private theorem split_entry (v : ∀ x, V x) (x : X) :
    v x = (coefficient L e v x) • unitPart L e v x := by
  by_cases h : L x
  · apply (e x h).injective
    rw [unitPart,coefficient,dite_eq_left h,dite_eq_left h,map_smul,
      LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  rw [unitPart,coefficient,dite_eq_right h,dite_eq_right h,one_smul]

private theorem line_ratio {W : Type} [AddCommGroup W] [Module F W] (b : W ≃ₗ[F] F)
    (u w : W) (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ c : Fˣ, u = (c : F) • w := by
  have hu' : b u ≠ 0 := (map_ne_zero_iff b b.injective).mpr hu
  have hw' : b w ≠ 0 := (map_ne_zero_iff b b.injective).mpr hw
  refine ⟨Units.mk0 (b u / b w) (div_ne_zero hu' hw'),b.injective ?_⟩
  rw [map_smul,smul_eq_mul,Units.val_mk0,div_mul_cancel₀ _ hw']

variable [Fintype X]

include e in
/-- The tensor maps agree projectively if their lifts agree
projectively away from an invariant set of line factors. -/
theorem rescale_lines (g : H) (σ : Equiv.Perm X) (f : ∀ x, V (σ x) ≃ₗ[F] V x)
    (hσ : ∀ x, L x → L (σ x)) (hπ : ∀ x, L x → L (M.π g x))
    (hf : ∀ x, ¬L x → ∃ c : Fˣ, ∀ v : ∀ j, V j,
      f x (v (σ x)) = (c : F) • M.move g v x) :
    ∃ c : Fˣ, ∀ z, permute F V σ f z = (c : F) • M.operator g z := by
  have h : ∀ x, ∃ c : Fˣ, ∀ v : ∀ j, V j, f x (unitPart L e v (σ x)) =
      (c : F) • M.move g (unitPart L e v) x := by
    intro x
    by_cases hx : L x
    · obtain ⟨c,hc⟩ := line_ratio (e x hx)
        (f x ((e _ (hσ x hx)).symm 1)) (M.lift g x ((e _ (hπ x hx)).symm 1))
        (by simp) (by simp)
      refine ⟨c,fun v => ?_⟩
      unfold move unitPart
      rw [dite_eq_left (hσ x hx),dite_eq_left (hπ x hx)]
      exact hc
    obtain ⟨c,hc⟩ := hf x hx
    exact ⟨c,fun v => hc (unitPart L e v)⟩
  choose c hc using h
  have he (v : ∀ x, V x) : permute F V σ f (tprod F (unitPart L e v)) =
      ((∏ x, c x : Fˣ) : F) • M.operator g (tprod F (unitPart L e v)) := by
    rw [permute_tprod,M.pure,show (fun x => f x (unitPart L e v (σ x))) =
        (fun x => (c x : F) • M.move g (unitPart L e v) x) from funext fun x => hc x v,
      MultilinearMap.map_smul_univ,Units.coe_prod]
    simp only [RingHom.id_apply]
  refine ⟨∏ x, c x,fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    have hv : tprod F v = (∏ x, coefficient L e v x) • tprod F (unitPart L e v) := by
      calc
        _ = tprod F (fun x => coefficient L e v x • unitPart L e v x) :=
          congrArg (tprod F) (funext (split_entry L e v))
        _ = _ := MultilinearMap.map_smul_univ _ _ _
    rw [hv,← mul_smul,map_smul,map_smul,he,smul_comm]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

end GI.Vector.Coordinates.TensorMotion
