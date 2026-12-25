module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Plan

@[expose] public section

/-!
# Pricing the mixed ordinary reduction at the original size

The current measure is substituted once into the local setup
and call bounds. Repeated visits spend their own local work,
and are separately charged by the mixed node count.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

namespace Plan

variable (t : Plan)


theorem number (F : Frame u) {p : Monomial} {N T : ℕ} (hm : u.measure ≤ p.eval T N) :
    7+6*F.taskMass ≤ ((Monomial.mk 0 4).substitute p).eval T N := by
  rw [Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (Router.length F).trans (Nat.pow_le_pow_left hm _)

theorem work (F : Frame u) (j : Internal d) (hd : 5 ≤ d)
    (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    setupCost u t.b (t.fee.eval (Scales.mk d).F u.measure) + (7+6*F.taskMass) *
      oneWork j u t.a t.rates t.domain (t.other.prices.work.eval (Scales.mk d).F j.measure) ≤
    t.totalWork.eval (Scales.mk d).F j.measure := by
  have hw := hm.trans (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.substitute_eval,Monomial.product_eval]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (number F hw) (t.single_work j u hw))
  apply le_trans _ ((Router.work t.b t.a t.rates t.fee).mono_size _ hw)
  exact (Nat.le_add_right _ _).trans (Router.total F t.b t.a t.rates t.fee)

theorem calls (F : Frame u) (j : Internal d)
    (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    (7+6*F.taskMass) *
      oneCalls j t.a t.rates t.domain (t.other.prices.calls.eval (Scales.mk d).P j.measure) ≤
    t.totalCalls.eval (Scales.mk d).P j.measure := by
  rw [totalCalls,Monomial.product_eval]
  exact Nat.mul_le_mul (number F hm) (t.single_calls j)

theorem other_work (j : Internal d) (ht : 0 < t.domain.eval (Scales.mk d).P j.measure)
    (hd : 5 ≤ d) :
    t.other.prices.work.eval (Scales.mk d).F j.measure ≤
      t.totalWork.eval (Scales.mk d).F j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := (Scales.mk d).F_pos
  have hp := lt_of_lt_of_le ht
    (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [Monomial.product_eval,Monomial.substitute_eval]
  exact ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hf h2)).trans
    (Nat.le_mul_of_pos_left _ ((Monomial.mk 0 4).pos hf hp))

theorem other_calls (j : Internal d) :
    t.other.prices.calls.eval (Scales.mk d).P j.measure ≤
      t.totalCalls.eval (Scales.mk d).P j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hp := (Scales.mk d).P_pos
  rw [totalCalls,Monomial.product_eval]
  exact ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hp h2)).trans
    (Nat.le_mul_of_pos_left _ (Monomial.pos _ hp ((by decide : 0 < 2).trans_le h2)))

end Plan

end Raised

end GI.Faithful.Ordinary.Frame
