module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Price.Width

@[expose] public section

/-!
# Row and top allowances for padded displays

The uniform row width can exceed the size of an occupied fiber.
The spare copy allowed in the local degree also covers empty rows,
so neither the row nor the index bound needs a positivity premise.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage

variable {d a k w e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

theorem heavy_cost {z : ℕ} (ha : 126 ≤ a) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+a)) (ht : z ≤ F.topLog) :
    z + w * Nat.clog 2 ((k*w)*(k*w)) + w * Nat.clog 2 ((k*w)*(k*w)) ≤
      F.scale * (reserve a).eval (Scales.mk d).P (Nat.clog 2 u.measure + 1) := by
  have hn := (heavy_degree ha hk hw).2
  have hx := (squarePower a).log_substitute (Scales.mk d) (N := u.measure)
    ((Nat.mul_le_mul hn hn).trans_eq
      (Monomial.product_eval (degreePower a) (degreePower a) _ _).symm)
  have hm : F.maxLog + 1 ≤ F.scale := by unfold Frame.scale; omega
  rw [← show sparseExponent a 0 = 33 + a by simp [sparseExponent]] at hw
  have hr : w * Nat.clog 2 ((k*w)*(k*w)) ≤
      F.scale * (rowPower a).eval (Scales.mk d).P (Nat.clog 2 u.measure + 1) := by
    apply le_trans (Nat.mul_le_mul (hw.trans (Nat.mul_le_mul_right _ hm))
      ((Nat.le_succ _).trans hx))
    simp only [rowPower,Monomial.eval,pow_one,pow_add]
    exact le_of_eq (by ac_rfl)
  have h1 := Monomial.plus_eval (Monomial.mk 0 0) (rowPower a) (Scales.mk d).P_pos
    (Frame.log_pos u)
  have h2 := Monomial.plus_eval ((Monomial.mk 0 0).plus (rowPower a)) (rowPower a)
    (Scales.mk d).P_pos (Frame.log_pos u)
  apply le_trans _ (Nat.mul_le_mul_left F.scale ((Nat.add_le_add_right h1 _).trans h2))
  rw [Nat.mul_add,Nat.mul_add,show (Monomial.mk 0 0).eval (Scales.mk d).P (Nat.clog 2 u.measure+1)
      = 1 by simp [Monomial.eval],mul_one]
  exact Nat.add_le_add (Nat.add_le_add (ht.trans (by unfold Frame.scale; omega)) hr) hr

theorem heavy_local (scope : R.Raised F p e) (budget : Raised.Budget a p e r c j)
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+a))
    {q : Monomial} (hs : Matching.Support c r q j)
    (hy : (Matching.base r q).eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
      (Raised.triplePrice (Raised.width a p) (Matching.base r)).eval (Scales.mk d).P
        (Nat.clog 2 j.measure+1)) :
    Input.Focus.Support R c r q w := by
  refine ⟨hs.bits,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (R.maxLog+1) budget.capacity)
  rw [Nat.mul_add]
  refine Nat.add_le_add ?_ (hy.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hd : 4 ≤ (Scales.mk d).P^2 := Nat.pow_le_pow_left (Scales.mk d).two_le_P 2
  have hr := hw.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ scope.localOrder))
  apply (Nat.mul_le_mul hd hr).trans
  simp only [copies,Monomial.eval,show sparseExponent a 0 = 33 + a by simp [sparseExponent],
    pow_add,pow_zero,mul_one]
  exact le_of_eq (by ac_rfl)

end GI.Faithful.Linked.Panel
