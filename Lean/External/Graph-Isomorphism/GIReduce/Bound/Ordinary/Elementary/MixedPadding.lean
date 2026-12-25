module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Elementary.MixedCost
public import GITheory.Group.Height.Outer.Order.Vector.Scale

@[expose] public section

/-!
# A common coefficient for all local groups

Use a fixed floor on the internal scale of the vector recursion.
The input domain, vector spaces, position group and local orders
are unchanged. The additional cost is a uniform monomial.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe u v w

variable {d k a R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R} (z : GI.Vector.Affine.Frame.Selection B)
    {G P : Type} {ι : Type v} {E : Type w} [Group G] [DecidableEq ι] [Field E]

noncomputable def vectorLimit (d : ℕ) := 100000*(Scales.mk d).vectorPad.r^2

noncomputable def paddedPrice (b : ℕ) : Monomial := ⟨b*Scales.vectorPadFactor,mixedExponent*b⟩

theorem vectorLimit_pos (d : ℕ) : 0 < vectorLimit d :=
  Nat.mul_pos (by decide) (Nat.pow_pos (Scales.mk d).vectorPad.r_pos)

theorem vectorLimit_depth (d : ℕ) :
    (Scales.mk d).vectorPad.d^10 ≤ 2 ^ vectorLimit d := by
  let s := (Scales.mk d).vectorPad
  have h : s.d ≤ 2 ^ s.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  refine (Nat.pow_le_pow_left h 10).trans ?_
  rw [← pow_mul,mul_comm s.r]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))

theorem padded_gamma {L : Type} [Group L] (h : Gamma d L) :
    Gamma (Scales.mk d).vectorPad.d L := by
  classical
  refine ⟨h.1,?_⟩
  intro S _ _ hs hn
  obtain ⟨f,hf⟩ := h.2 S hs hn
  let e := Fin.castLEEmb (Scales.mk d).vectorPad_ge
  exact ⟨(Equiv.Perm.viaEmbeddingHom e).comp f,(Equiv.Perm.viaEmbeddingHom_injective e).comp hf⟩

variable {l : ℕ} (N : Node.{u} G ι P E l) (A : N.A.Assignment z.family.T)
    (hl : 2 ^ Fintype.card N.A.LetterRow ≤ C.child.dimension ^ 128)

include A hl

theorem mixed_padded_price (main : GI.CFSG.Factors) (b : ℕ) :
    2 ^ (b * (Vector.omegaWeight N + (Scales.mk d).vectorPad.d)) ≤
      (paddedPrice b).eval (Scales.mk d).F j.measure := by
  rw [add_comm (Vector.omegaWeight N),mul_add,pow_add,mul_comm b (Vector.omegaWeight N),
    pow_mul _ (Vector.omegaWeight N),paddedPrice,Monomial.eval,pow_mul j.measure]
  exact Nat.mul_le_mul ((Scales.mk d).vectorPad_exp hd b)
    (Nat.pow_le_pow_left (mixed_weight x t C z N A hl main) b)

theorem mixed_padded_degree (hm : Nat.log 2 C.child.dimension ≤ d^5) :
    N.degree ≤ (Scales.mk d).vectorPad.d^10 :=
  (mixed_degree x t C z N A hl hm).trans (Nat.pow_le_pow_left (Scales.mk d).vectorPad_ge _)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
