module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Membership
public import GIReduce.Bound.Ordinary.Elementary.MixedAdaptive

@[expose] public section

/-!
# Tariffs at the original degree

The scale used in the recursion may depend on the module dimension.
Both the exponential weight and the charge for every auxiliary span
request fit monomials in the original scale and input size.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple GI.Selection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

noncomputable def variableDegree : Monomial := ⟨Scales.vectorPadFactor,2*16⟩

noncomputable def mixedTariff (u : Monomial) (b : ℕ) : Monomial :=
  let visits := adaptivePrice Vector.State.factor
  let queries := adaptivePrice Vector.State.totalFactor
  let span := u.product (Perfect.raise variableDegree (letterFactor*6*b))
  (visits.plus queries).plus (queries.product span)

variable {d k a b R l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R} (z : GI.Vector.Affine.Frame.Selection B)
    {G P ι E : Type} [Group G] [DecidableEq ι] [Field E]
    (M : Node.{0} G ι P E l) (A : M.A.Assignment z.family.T)
    (hl : 2 ^ Fintype.card M.A.LetterRow ≤ C.child.dimension ^ 128)

include A hl in
theorem mixed_tariff (main : GI.CFSG.Factors) (u : Monomial) (b : ℕ) :
    M.tariff (adaptive d C.child.dimension) (u.eval (Scales.mk d).F j.measure) b ≤
      (mixedTariff u b).eval (Scales.mk d).F j.measure := by
  have hv := mixed_adaptive_price x t C z M A hl main Vector.State.factor
  have hq := mixed_adaptive_price x t C z M A hl main Vector.State.totalFactor
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
  rw [Monomial.product_eval,Monomial.product_eval,Perfect.raise_eval]
  refine Nat.add_le_add ((Nat.add_le_add hv hq).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)) (Nat.mul_le_mul hq ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_adaptive x t C) _)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
