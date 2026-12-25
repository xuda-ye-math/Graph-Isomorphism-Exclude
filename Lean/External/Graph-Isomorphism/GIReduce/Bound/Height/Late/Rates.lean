module

public import GIReduce.Bound.Height.Meeting.Recovery
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Schedule

@[expose] public section

/-!
# Fixed original-size prices for the late rows

The common comparison uses a specified root tariff. The additional
cost is the recovery fee paid three times and the terminal tests
for the two restoration calls. The size allowance includes a
possible temporary duplicate.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.Late

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

variable {d k : ℕ} {j u v : Internal d} {R : Frame j} {F : Frame u} {H : Frame v}
    (t : Plan) (table : Rules)

def domain := copySize.substitute t.domain

def exits := combined t.a (domain t) t.depth t.rates

def overhead :=
  (Monomial.mk 0 1).product ((t.fee.plus (Stage.exitWork t.a t.rates.operation)).substitute
    (domain t).asWork)

def tariff : Rules :=
  let common := (exits t).pool table
  {common with prices :=
    ⟨table.prices.work.plus (overhead t),table.prices.calls.plus ⟨0,1⟩,common.prices.bits⟩}

def provision : Plan := { t with other := t.other.pool (tariff t table) }

theorem sized (h : t.Sized) : (provision t table).Sized := h

theorem prior (j : Internal d) : RulesWithin j t.other (provision t table).other :=
  RulesWithin.left _ _ _

theorem comparison (j : Internal d) :
    RulesWithin j table (tariff t table) :=
  let h := RulesWithin.right j (exits t) table
  ⟨h.bits,h.ambient,h.base,h.index⟩

theorem grant (j : Internal d) :
    Grant t.a (domain t) t.depth t.rates (tariff t table) j :=
  let h := RulesWithin.left j (exits t) table
  (Raised.grant t.a _ _ _ j).widen ⟨h.bits,h.ambient,h.base,h.index⟩

def work (table : Rules) (j : Internal d) :=
  table.prices.work.eval (Scales.mk d).F j.measure

def calls (table : Rules) (j : Internal d) :=
  table.prices.calls.eval (Scales.mk d).P j.measure

theorem overhead_le (hd : 5 ≤ d) (hm : u.measure ≤ (domain t).eval (Scales.mk d).P j.measure) :
    3*t.fee.eval (Scales.mk d).F u.measure +
      2*(Stage.exitWork t.a t.rates.operation).eval (Scales.mk d).F u.measure ≤
      (overhead t).eval (Scales.mk d).F j.measure := by
  let rate := Stage.exitWork t.a t.rates.operation
  have h2 := (by decide : 2 ≤ 16).trans u.min_measure
  have hb := (Monomial.plus_eval t.fee rate (Scales.mk d).F_pos h2).trans
    ((t.fee.plus rate).mono_size _ (hm.trans
      ((domain t).work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)))
  rw [overhead,Monomial.product_eval,Monomial.substitute_eval,
    show (Monomial.mk 0 1).eval (Scales.mk d).F j.measure = j.measure by simp [Monomial.eval]]
  apply le_trans _ (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ ((by decide : 3 ≤ 16).trans j.min_measure))
    (Nat.mul_le_mul_right _ ((by decide : 2 ≤ 16).trans j.min_measure))

theorem work_le (hd : 5 ≤ d) (hm : u.measure ≤ (domain t).eval (Scales.mk d).P j.measure) :
    lateWork t.a t.rates.operation u.measure (work table j)
      (t.fee.eval (Scales.mk d).F u.measure) (Scales.mk d) ≤ work (tariff t table) j := by
  rw [lateWork,Nat.add_assoc]
  exact (Nat.add_le_add_left (overhead_le t hd hm) _).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure))

theorem calls_le (j : Internal d) : calls table j + 2 ≤ calls (tariff t table) j := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  exact (Nat.add_le_add_left (show 2 ≤ (Monomial.mk 0 1).eval (Scales.mk d).P j.measure by
    simpa [Monomial.eval] using h2) _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos h2)

end GI.Faithful.Ordinary.Frame.Raised.Late
