module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Branch

@[expose] public section

/-!
# Size of the paired domains and transversals

The adaptive local-order bound sizes the regular domains. Its
FPT price absorbs the dependence on the module dimension. The
polynomial charge includes the transversal comparisons and one
paired kernel list and lifting pass per branch.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Simple GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

def indexPrice : Monomial := ⟨0,2*838⟩

noncomputable def mixedPoints : Monomial :=
  (Perfect.raise variableDegree (64*100000)).product ⟨0,2*(128+2)⟩

def panel (c l n : ℕ) :=
  let w := c*(1+2*n^2)
  c*(w+w*w) + c*(n^2 + (l+n)*(n+l) + (l^2+1))

noncomputable def panelPrice : Monomial :=
  Perfect.raise (((indexPrice.plus mixedPoints).plus ⟨0,1⟩).plus ⟨0,0⟩) 13

theorem panel_bound {S c l n : ℕ} (h : 2 ≤ S) (hc : c ≤ S) (hl : l ≤ S) (hn : n ≤ S) :
    panel c l n ≤ S^13 := by
  have he := Size.one ((by decide : 1 ≤ 2).trans h)
  have h₁ := Size.one hc
  have h₂ := Nat.pow_le_pow_left hn 2
  have hw := Size.mul h₁ (Size.plus h he (Size.mul (Size.one h) h₂))
  have hr := Size.mul h₁ (Size.plus h hw (Size.mul hw hw))
  have hv := Size.mul (Size.add h (Size.one hl) (Size.one hn))
    (Size.add h (Size.one hn) (Size.one hl))
  have hx := Size.plus h (Nat.pow_le_pow_left hl 2) he
  have hb := Size.mul h₁ (Size.plus h (Size.plus h h₂ hv) hx)
  exact Size.plus h hr hb

variable {d k a R l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)

set_option exponentiation.threshold 2048 in
theorem index_price : C.child.dimension^838 ≤ indexPrice.eval (Scales.mk d).F j.measure := by
  rw [indexPrice,Monomial.eval,pow_zero,one_mul,pow_mul]
  exact Nat.pow_le_pow_left (child_dimension x t C) _

private theorem limit_price {t b : ℕ} {s : Scales} (h : 2 ≤ s.d)
    (hp : s.F ≤ b) : 2^(t*s.r^2) ≤ b^(64*t) := by
  rw [mul_comm t,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((s.P_le_F_pow h).trans (Nat.pow_le_pow_left hp _)) _

set_option exponentiation.threshold 512 in
theorem points_price :
    C.child.dimension^(128+2) * 2^adaptiveWidth d C.child.dimension ≤
      mixedPoints.eval (Scales.mk d).F j.measure := by
  have h := ((by decide : 2 ≤ 5).trans hd).trans (adaptive_ge d C.child.dimension)
  rw [mixedPoints,Monomial.product_eval,Perfect.raise_eval,
    show (Monomial.mk 0 (2*(128+2))).eval (Scales.mk d).F j.measure = j.measure^(2*(128+2))
      by rw [Monomial.eval,pow_zero,one_mul]]
  have hx := (Nat.pow_le_pow_left (child_dimension x t C) (128+2)).trans_eq
    (pow_mul j.measure 2 (128+2)).symm
  rw [mul_comm]
  apply Nat.mul_le_mul _ hx
  apply limit_price h
  exact child_adaptive x t C

set_option exponentiation.threshold 2048 in
theorem panel_price :
    panel (C.child.dimension^838) (C.child.dimension^(128+2)*2^adaptiveWidth d C.child.dimension) F.degree ≤
      panelPrice.eval (Scales.mk d).F j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have h₁ := (Scales.mk d).F_pos
  let T := (Scales.mk d).F
  have h := Nat.add_le_add (index_price x t C) (points_price x t C)
  have hh := h.trans (Monomial.plus_eval _ _ h₁ h₂)
  have he : F.degree ≤ (Monomial.mk 0 1).eval T j.measure := by
    rw [Monomial.eval,pow_zero,pow_one,one_mul]
    exact F.degree_le.trans j.degree_le_measure
  have hi := (Nat.add_le_add hh he).trans (Monomial.plus_eval _ _ h₁ h₂)
  have hf : 1 ≤ (Monomial.mk 0 0).eval T j.measure := by simp [Monomial.eval]
  have hj := (Nat.add_le_add hi hf).trans (Monomial.plus_eval _ _ h₁ h₂)
  have hm : 0 < C.child.dimension^838 := Nat.pow_pos C.positive
  rw [panelPrice,Perfect.raise_eval]
  apply panel_bound <;> omega

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
