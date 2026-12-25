module

public import GITheory.Group.Geck.LongMatrices

@[expose] public section

/-!
# Simple Weyl words in the Geck representation

The formulas at the two distinguished roots and on the Cartan block
are independent of root length. They require no restriction on the
characteristic of the coefficient field.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

def weyl (c : Eˣ) : (Index b → E) ≃ₗ[E] (Index b → E) :=
  positive i c.val * negative i (-c.val⁻¹) * positive i c.val

def torus (c : Eˣ) : (Index b → E) ≃ₗ[E] (Index b → E) :=
  weyl i c * weyl i (-1)

theorem weyl_mem (c : Eˣ) : weyl i c ∈ group b E :=
  (group b E).mul_mem ((group b E).mul_mem (positive_mem i _) (negative_mem i _)) (positive_mem i _)

theorem torus_mem (c : Eˣ) : torus i c ∈ group b E :=
  (group b E).mul_mem (weyl_mem i c) (weyl_mem i _)

private theorem positive_axis (a : E) (x : Index b → E) :
    positive i a x (.inr i) =
      x (.inr i) + a * total i x + a^2 * x (.inr (P.reflectionPerm i i)) := by
  change step i a x (.inr i) = _
  simp [step]

private theorem positive_other (a : E) (x : Index b → E) :
    positive i a x (.inr (P.reflectionPerm i i)) = x (.inr (P.reflectionPerm i i)) :=
  step_opposite i a x

private theorem positive_total (a : E) (x : Index b → E) :
    total i (positive i a x) = total i x + 2 * a * x (.inr (P.reflectionPerm i i)) :=
  total_step i a x

omit [Fintype ι] [P.IsReduced] in
private theorem total_flip (x : Index b → E) : total i (flip b E x) = total i x := rfl

omit [Fintype ι] [P.IsReduced] in
private theorem flip_other (x : Index b → E) :
    flip b E x (.inr (P.reflectionPerm i i)) = x (.inr i) :=
  congrArg (fun k => x (.inr k)) (P.indexNeg.neg_neg i)

private theorem negative_axis (a : E) (x : Index b → E) :
    negative i a x (.inr i) = x (.inr i) := by
  rw [negative,mul_apply_eq_comp,mul_apply_eq_comp,flip_right,positive_other,flip_other]

private theorem negative_other (a : E) (x : Index b → E) :
    negative i a x (.inr (P.reflectionPerm i i)) =
      x (.inr (P.reflectionPerm i i)) + a * total i x + a^2 * x (.inr i) := by
  rw [negative,mul_apply_eq_comp,mul_apply_eq_comp,flip_other,positive_axis,
    flip_right,total_flip,flip_other]

private theorem negative_total (a : E) (x : Index b → E) :
    total i (negative i a x) = total i x + 2 * a * x (.inr i) := by
  rw [negative,mul_apply_eq_comp,mul_apply_eq_comp,total_flip,positive_total,
    total_flip,flip_other]

theorem weyl_axis (c : Eˣ) (x : Index b → E) :
    weyl i c x (.inr i) = c.val ^ 2 * x (.inr (P.reflectionPerm i i)) := by
  simp only [weyl,mul_apply_eq_comp,positive_axis,negative_axis,positive_other,
    negative_other,positive_total,negative_total]
  field_simp
  ring

theorem weyl_other (c : Eˣ) (x : Index b → E) :
    weyl i c x (.inr (P.reflectionPerm i i)) = c.val⁻¹ ^ 2 * x (.inr i) := by
  simp only [weyl,mul_apply_eq_comp,positive_axis,positive_other,negative_other,positive_total]
  field_simp
  ring

theorem weyl_cartan (c : Eˣ) (x : Index b → E) (j : b.support) :
    weyl i c x (.inl j) = x (.inl j) - if j = i then total i x else 0 := by
  by_cases hj : j = i
  · subst j
    simp only [weyl,mul_apply_eq_comp,positive_left,negative_left,positive_axis,
      positive_other,negative_other,positive_total,ite_true]
    field_simp
    ring
  · simp [weyl,positive_left,negative_left,hj]

theorem weyl_left (x : Index b → E) (hx : ∀ j, x (.inl j) = 0) (j : b.support) :
    weyl i 1 x (.inl j) = 0 := by
  simp [weyl_cartan,total,hx]

theorem weyl_one_neg_one : weyl i (1 : Eˣ) * weyl i (-1) = 1 := by
  have hu : positive i (1:E) * positive i (-1) = 1 := by
    rw [← positive_add,add_neg_cancel]
    exact LinearEquiv.ext (step_zero i)
  have hl : negative i (-1:E) * negative i 1 = 1 := by
    rw [← negative_add,neg_add_cancel]
    exact LinearEquiv.ext (fun x => by
      simp only [negative,mul_apply_eq_comp]
      change flip b E (step i 0 (flip b E x)) = x
      rw [step_zero,flip_twice])
  simp only [weyl,Units.val_neg,Units.val_one,inv_neg,inv_one,neg_neg]
  rw [mul_assoc,← mul_assoc (positive i (1:E)),← mul_assoc (positive i (1:E)),
    hu,one_mul,← mul_assoc,mul_assoc (positive i (1:E)),hl,mul_one,hu]

theorem torus_left (c : Eˣ) (x : Index b → E) (j : b.support) :
    torus i c x (.inl j) = x (.inl j) := by
  rw [torus,mul_apply_eq_comp,weyl_cartan,← weyl_cartan i 1,
    ← mul_apply_eq_comp,weyl_one_neg_one]
  rfl

end GI.Geck.Bruhat
end
