module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Active

@[expose] public section

/-!
# Two local computations inside one preliminary stage

Both the preliminary projection and its paired matching may use the
full local price independently. Their sum still fits one third of
the root node price on every transcript.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound

variable {d e : ℕ} {t : Raised.Plan}

private theorem sixth_reserve {T N : ℕ} {p : Monomial} (h : 2 ≤ p.eval T N) :
    6 ≤ ((Monomial.mk 0 4).substitute p).eval T N := by
  rw [Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (by decide : 6 ≤ 2^4).trans (Nat.pow_le_pow_left h _)

private theorem sixth_size (h : Mixed.Budget t e) (j : Internal d) :
    2 ≤ t.domain.eval (Scales.mk d).P j.measure :=
  ((by decide : 2 ≤ 16).trans j.min_measure).trans
    ((Mixed.packet_original d _ e).trans (h.domain d _))

theorem half_stage_work (hd : 5 ≤ d) (h : Mixed.Budget t e) (j : Internal d) :
    localWork t.other j ≤ work t j / 6 := by
  have hf := GI.Quartic.work_pos d
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hm := (sixth_size h j).trans
    (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hm.trans (GI.Quartic.old_eval_le hd _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 6),Nat.mul_comm]
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Monomial.product_eval]
  exact Nat.mul_le_mul (sixth_reserve hq)
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2))

theorem half_stage_calls (h : Mixed.Budget t e) (j : Internal d) :
    localCalls t.other j ≤ calls t j / 6 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 6),Nat.mul_comm]
  change _ ≤ t.totalCalls.eval (Scales.mk d).P j.measure
  rw [Raised.Plan.totalCalls,Monomial.product_eval]
  exact Nat.mul_le_mul (sixth_reserve (sixth_size h j))
    ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))

end GI.Faithful.Ordinary.Frame.Quartic
