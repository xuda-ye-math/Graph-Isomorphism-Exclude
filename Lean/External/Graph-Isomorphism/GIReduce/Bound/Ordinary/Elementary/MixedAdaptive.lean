module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Elementary.AdaptiveScale

@[expose] public section

/-!
# Mixed transport bounds without a dimension case split

At most 130 binary log dimensions of positions are charged to the
adjusted degree. All exponential work then fits an explicit monomial
in the original graph scale and ordinary task size.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe u v w

variable {d k a R l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R} (z : GI.Vector.Affine.Frame.Selection B)
    {G P : Type} {ι : Type v} {E : Type w} [Group G] [DecidableEq ι] [Field E]
    (N : Node.{u} G ι P E l) (A : N.A.Assignment z.family.T)
    (hl : 2 ^ Fintype.card N.A.LetterRow ≤ C.child.dimension ^ 128)

noncomputable def adaptivePrice (b : ℕ) : Monomial :=
  ⟨b*Scales.vectorPadFactor,(2*16 + mixedExponent)*b⟩

theorem child_adaptive :
    (adaptive d C.child.dimension).F ≤
      (Scales.mk d).F ^ Scales.vectorPadFactor * j.measure ^ (2*16) := by
  rw [pow_mul j.measure]
  exact (adaptive_F hd C.positive).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_dimension x t C) 16))

include A hl

theorem mixed_adaptive_degree :
    N.degree ≤ (adaptive d C.child.dimension).d^10 := by
  let s := adaptive d C.child.dimension
  have h : 128 + 2 ≤ s.d ^ 8 :=
    (by decide : 128 + 2 ≤ 5^8).trans (Nat.pow_le_pow_left (hd.trans (adaptive_ge d _)) _)
  have h₁ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C.child.dimension).le
  have hu := (mixed_positions x t C z N A hl).trans (Nat.pow_le_pow_left h₁ _)
  rw [← pow_mul] at hu
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu).trans
    ((Nat.mul_le_mul (adaptive_log d _) h).trans_eq (pow_add s.d 2 8).symm)

theorem mixed_adaptive_price (main : GI.CFSG.Factors) (b : ℕ) :
    2 ^ (b * (Vector.omegaWeight N + (adaptive d C.child.dimension).d)) ≤
      (adaptivePrice b).eval (Scales.mk d).F j.measure := by
  let s := adaptive d C.child.dimension
  have h := Nat.mul_le_mul (s.W_le_F.trans (child_adaptive x t C))
    (mixed_weight x t C z N A hl main)
  rw [mul_assoc,← pow_add] at h
  rw [mul_comm b,add_comm (Vector.omegaWeight N),pow_mul,pow_add,adaptivePrice,Monomial.eval,
    mul_comm b Scales.vectorPadFactor,pow_mul (Scales.mk d).F,pow_mul j.measure,← mul_pow]
  exact Nat.pow_le_pow_left h b

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
