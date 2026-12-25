module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Elementary.MixedAdaptive

@[expose] public section

/-!
# Pricing a complete family of chief slots

The mixed procedure needs two separate bounds, one on the count of
the slots and one on the product of their local widths. They need
not themselves be independent inner factors. The price includes
the extra exponent for the factors omitted by greedy selection.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple GI.Selection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe u v w

variable {d k l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {G P I : Type} {ι : Type v} {E : Type w} [Group G] [DecidableEq ι] [Field E]
    {T : I → Type} [Fintype I] [∀ i, Group (T i)] [∀ i, Finite (T i)]
    (N : Node.{u} G ι P E l) (A : N.A.Assignment T)
    (hl : 2 ^ Fintype.card N.A.LetterRow ≤ C.child.dimension ^ 128)
    (count : 2 ^ Fintype.card I ≤ C.child.dimension ^ 2)

noncomputable def wideSlotExponent : ℕ := 4*GI.CFSG.Scale.outerPower*(257+GI.CFSG.Scale.outerPower)*5

noncomputable def wideExponent : ℕ := 2*128 + wideSlotExponent

noncomputable def widePrice (b : ℕ) : Monomial :=
  ⟨b*Scales.vectorPadFactor,(2*16 + wideExponent)*b⟩

include x t C A hl

omit [∀ i, Finite (T i)] in
include count in
theorem wide_positions : 2 ^ N.degree ≤ C.child.dimension ^ (128 + 2) := by
  have hs := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Fintype.card_le_of_injective A.slot A.slot.injective)).trans count
  have hc : Fintype.card N.A.LetterRow + Fintype.card N.A.LocalRow = N.degree := by
    have h : Fintype.card N.A.LocalRow = N.degree - Fintype.card N.A.LetterRow :=
      Fintype.card_subtype_compl (fun x => N.A.letter (N.A.color x) = true)
    rw [h,Nat.add_sub_of_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]
  rw [← hc,pow_add,pow_add]
  exact Nat.mul_le_mul hl hs

omit [∀ i, Finite (T i)] in
include count in
theorem wide_degree : N.degree ≤ (adaptive d C.child.dimension).d^10 := by
  let s := adaptive d C.child.dimension
  have h : 128 + 2 ≤ s.d ^ 8 :=
    (by decide : 128 + 2 ≤ 5^8).trans (Nat.pow_le_pow_left (hd.trans (adaptive_ge d _)) _)
  have h₁ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C.child.dimension).le
  have hu := (wide_positions x t C N A hl count).trans (Nat.pow_le_pow_left h₁ _)
  rw [← pow_mul] at hu
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu).trans
    ((Nat.mul_le_mul (adaptive_log d _) h).trans_eq (pow_add s.d 2 8).symm)

variable (weight : 2 ^ omegaSum (fun i => GI.Vector.Source.width (T i)) ≤
    j.measure ^ wideSlotExponent)

include weight

theorem wide_weight : 2 ^ Vector.omegaWeight N ≤ j.measure ^ wideExponent := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (N.omega_le A)).trans ?_
  rw [pow_add,wideExponent,pow_add,pow_mul]
  exact Nat.mul_le_mul (hl.trans (Nat.pow_le_pow_left (child_dimension x t C) 128)) weight

theorem wide_price (b : ℕ) :
    2 ^ (b * (Vector.omegaWeight N + (adaptive d C.child.dimension).d)) ≤
      (widePrice b).eval (Scales.mk d).F j.measure := by
  let s := adaptive d C.child.dimension
  have h := Nat.mul_le_mul (s.W_le_F.trans (child_adaptive x t C))
    (wide_weight x t C N A hl weight)
  rw [mul_assoc,← pow_add] at h
  rw [mul_comm b,add_comm (Vector.omegaWeight N),pow_mul,pow_add,widePrice,Monomial.eval,
    mul_comm b Scales.vectorPadFactor,pow_mul (Scales.mk d).F,pow_mul j.measure,← mul_pow]
  exact Nat.pow_le_pow_left h b

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
