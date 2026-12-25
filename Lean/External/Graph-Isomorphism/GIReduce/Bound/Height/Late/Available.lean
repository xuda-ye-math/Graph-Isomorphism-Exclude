module

public import GIReduce.Bound.Height.Late.Rates

@[expose] public section

/-!
# Including the late tariff in a shared pool

A comparison subroutine and both terminal restoration tests can
use the original service. The work and call allowances for each
late piece are bounded by the residual rate of the plan, before
multiplication by the number of pieces at this node.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.Late

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

variable {d k : ℕ} {j u v : Internal d} {R : Frame j} {F : Frame u} {H : Frame v}
    (t : Plan) (table : Rules)

structure Fits (j : Internal d) (c q : Rules) : Prop extends RulesWithin j c q where
  localWork : work c j ≤ work q j
  localCalls : calls c j ≤ calls q j

namespace Fits

variable {c q u : Rules}

theorem trans (h : Fits j c q) (g : Fits j q u) : Fits j c u :=
  ⟨h.toRulesWithin.trans g.toRulesWithin,h.localWork.trans g.localWork,h.localCalls.trans g.localCalls⟩

theorem left (j : Internal d) (c q : Rules) : Fits j c (c.pool q) :=
  let h2 := (by decide : 2 ≤ 16).trans j.min_measure
  ⟨RulesWithin.left _ _ _,
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos h2),
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos h2)⟩

theorem right (j : Internal d) (c q : Rules) : Fits j q (c.pool q) :=
  let h2 := (by decide : 2 ≤ 16).trans j.min_measure
  ⟨RulesWithin.right _ _ _,
    (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos h2),
    (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos h2)⟩

end Fits

abbrev Available (j : Internal d) := Fits j (tariff t table) t.other

theorem provided (j : Internal d) : Available (provision t table) table j :=
  Fits.right j _ _

namespace Available

variable {t table} (h : Available t table j)

include h

theorem compare : RulesWithin j table t.rules :=
  (comparison t table j).trans (h.toRulesWithin.trans (t.other_within j))

theorem permit : Grant t.a (domain t) t.depth t.rates t.rules j :=
  (grant t table j).widen (h.toRulesWithin.trans (t.other_within j))

theorem cost (hd : 5 ≤ d) (scope : R.Raised F (domain t) t.depth) :
    lateWork t.a t.rates.operation u.measure (work table j)
      (t.fee.eval (Scales.mk d).F u.measure) (Scales.mk d) ≤ work t.other j :=
  (work_le t table hd scope.measure).trans h.localWork

theorem count : calls table j + 2 ≤ calls t.other j :=
  (calls_le t table j).trans h.localCalls

end Available

end GI.Faithful.Ordinary.Frame.Raised.Late
