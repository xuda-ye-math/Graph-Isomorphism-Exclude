module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Elementary.ChainCost
public import GIReduce.Bound.Ordinary.Elementary.MixedWeight

@[expose] public section

/-!
# Charges for mixed calls on a homogeneous child

Nonletter positions inject into the selected slots. The contribution of
the retained letters is bounded separately by the product estimate on
the four subsets per compressed slot. All estimates use the size of the
original ordinary task, independently of the restriction chain.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple GI.Selection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe u v w

variable {d k a R l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R} (z : GI.Vector.Affine.Frame.Selection B)
    {G P : Type} {ι : Type v} {E : Type w} [Group G] [DecidableEq ι] [Field E]
    (N : Node.{u} G ι P E l) (A : N.A.Assignment z.family.T)
    (hl : 2 ^ Fintype.card N.A.LetterRow ≤ C.child.dimension ^ 128)

noncomputable def slotExponent : ℕ := 2*GI.CFSG.Scale.outerPower*5

noncomputable def mixedExponent : ℕ := 2*128 + slotExponent

noncomputable def mixedPrice (b : ℕ) : Monomial := ⟨b,mixedExponent*b⟩

include A hl

theorem mixed_weight (main : GI.CFSG.Factors) :
    2 ^ Vector.omegaWeight N ≤ j.measure ^ mixedExponent := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (N.omega_le A)).trans ?_
  rw [pow_add,mixedExponent,pow_add,pow_mul]
  exact Nat.mul_le_mul (hl.trans (Nat.pow_le_pow_left (child_dimension x t C) 128))
    ((child_weight x t C z main (fun _ => le_rfl)).trans
      (Nat.pow_le_pow_left j.degree_le_measure slotExponent))

theorem mixed_price (main : GI.CFSG.Factors) (b : ℕ) :
    2 ^ (b * (Vector.omegaWeight N + d)) ≤
      (mixedPrice b).eval (Scales.mk d).F j.measure := by
  rw [mul_comm b,add_comm (Vector.omegaWeight N),pow_mul,pow_add,mul_pow,
    mixedPrice,Monomial.eval,pow_mul j.measure]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Scales.mk d).W_le_F b)
    (Nat.pow_le_pow_left (mixed_weight x t C z N A hl main) b)

theorem mixed_positions :
    2 ^ N.degree ≤ C.child.dimension ^ (128 + 2) := by
  have hs : 2 ^ Fintype.card N.A.LocalRow ≤ C.child.dimension ^ 2 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Fintype.card_le_of_injective A.slot A.slot.injective).trans z.slots)).trans
        (B.charge.trans ?_)
    rw [C.child.dimension_eq]
    exact C.child.action.slotDegree_le _
  have hc : Fintype.card N.A.LetterRow + Fintype.card N.A.LocalRow = N.degree := by
    have h : Fintype.card N.A.LocalRow = N.degree - Fintype.card N.A.LetterRow :=
      Fintype.card_subtype_compl (fun x => N.A.letter (N.A.color x) = true)
    rw [h,Nat.add_sub_of_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]
  rw [← hc,pow_add,pow_add]
  exact Nat.mul_le_mul hl hs

theorem mixed_degree (hm : Nat.log 2 C.child.dimension ≤ d^5) : N.degree ≤ d^10 := by
  have h₁ : C.child.dimension ≤ 2 ^ (d^5+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hm))
  have h₂ : 260 ≤ d ^ 5 :=
    (by decide : 260 ≤ 5^5).trans (Nat.pow_le_pow_left hd _)
  have hu := (mixed_positions x t C z N A hl).trans (Nat.pow_le_pow_left h₁ _)
  rw [← pow_mul] at hu
  refine ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu).trans ?_
  rw [show d^10 = d^5 * d^5 by rw [← pow_add]]
  exact le_trans (by omega : (d^5+1)*(128+2) ≤ d^5*260) (Nat.mul_le_mul_left _ h₂)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
