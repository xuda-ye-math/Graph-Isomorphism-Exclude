module

public import GITheory.Group.Height.Outer.Geck.Weyl.Diagonal

@[expose] public section

/-!
# Rank-one factorization of an opposite simple root element

The signed reflection reverses the torus parameter. The defining Weyl
word can then be solved for the middle negative root element.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

theorem torus_one : torus i (1 : Eˣ) = 1 := weyl_one_neg_one i

theorem torus_mul (c d : Eˣ) : torus i (c*d) = torus i c * torus i d := by
  apply LinearEquiv.ext
  intro x
  funext k
  cases k with
  | inl => simp only [mul_apply_eq_comp,torus_left]
  | inr => simp only [mul_apply_eq_comp,torus_right,Units.val_mul,mul_zpow,mul_assoc]

theorem torus_inv (c : Eˣ) : torus i c⁻¹ = (torus i c)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← torus_mul,inv_mul_cancel,torus_one]

theorem torus_total (j : b.support) (c : Eˣ) (x : Index b → E) :
    total j (torus i c x) = total j x := by
  simp only [total,torus_left]

theorem torus_weyl (c : Eˣ) : torus i c * weyl i 1 = weyl i c := by
  rw [torus,mul_assoc,mul_eq_one_comm.mp (weyl_one_neg_one i),mul_one]

theorem weyl_torus (c : Eˣ) : weyl i 1 * torus i c = weyl i c⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext k
  cases k with
  | inl j => rw [mul_apply_eq_comp,weyl_cartan,torus_left,torus_total,weyl_cartan]
  | inr k =>
    rw [mul_apply_eq_comp,weyl_sign,torus_right,reflect,weyl_root,Units.val_inv_eq_inv_val,
      inv_zpow,zpow_neg]
    ring

theorem positive_zero : positive i (0:E) = 1 := LinearEquiv.ext (step_zero i)

theorem negative_zero : negative i (0:E) = 1 := by
  apply LinearEquiv.ext
  intro x
  rw [negative,positive_zero,mul_one,mul_apply_eq_comp,flip_twice]
  rfl

theorem rank_one_unit (t : Eˣ) :
    negative i t.val = positive i t.val⁻¹ * weyl i 1 * torus i (-t) * positive i t.val⁻¹ := by
  rw [mul_assoc (positive i t.val⁻¹) (weyl i _),weyl_torus,weyl,Units.val_inv_eq_inv_val,
    Units.val_neg,inv_neg,inv_neg,inv_inv,neg_neg]
  rw [← mul_assoc,← mul_assoc,← positive_add,add_neg_cancel,positive_zero,one_mul,
    mul_assoc,← positive_add,neg_add_cancel,positive_zero,mul_one]

theorem rank_one {t : E} (ht : t ≠ 0) :
    negative i t = positive i t⁻¹ * weyl i 1 * torus i (-(Units.mk0 t ht)) * positive i t⁻¹ :=
  rank_one_unit i (Units.mk0 t ht)

end GI.Geck.Bruhat
