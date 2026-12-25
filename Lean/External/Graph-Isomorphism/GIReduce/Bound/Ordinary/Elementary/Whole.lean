module

public import GIReduce.Bound.Ordinary.Elementary.Refine

@[expose] public section

/-!
# The whole group over a trivial top

Every internal intersection admits this mixed dialogue, without
any test on the number of positions, initial order or terminal
layers. Its only nonordinary questions are wide active equations.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Simple GI.Tables

variable {d a b k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    {F : Frame j}

namespace Active

def weight : Active F hd q k → ℕ
  | .ordinary _ => 0
  | .linear .. | .perfect .. => 1

theorem threshold (l : List (Active F hd q k)) :
    2 ^ ((l.map weight).sum * (d+2+Nat.clog 2 (j.single hd).measure)^k) ≤
      (l.map order).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,Nat.add_mul,pow_add]
    apply Nat.mul_le_mul _ ih
    cases x with
    | ordinary => simp [weight,order]
    | linear z _ _ _ _ _ | perfect z _ _ _ =>
      rw [weight,Nat.one_mul]
      exact z.request.task.large.le.trans_eq z.request.task.order.symm

end Active

namespace Whole

variable (hd : 5 ≤ d) (ord : ExceptionalOrder.{0} d a)
    (s : Matching.Kit c q r j a b) (e : ℕ)

theorem fits : Fits (whole j) hd c ord :=
  fits_of_reached _ _ _ _ whole_reaches

def run : Active.Tree (whole j) hd q c.index j.Reply :=
  (perform (whole_exact j) s e (fits hd ord)).substitute
    (Ticket.ask (whole_exact j) whole_small)

variable (f : Active.Answers (whole j) hd q c.index)

theorem correct (hf : ∀ y ∈ (run hd ord s e).requests f, y.Good (f y)) :
    j.Good ((run hd ord s e).run f) := by
  rw [run,Query.run_substitute]
  exact Completion.correct _ _ _ _ _ (Ticket.ask_good _ _ _ _ hf)

theorem calls_bound :
    ((run hd ord s e).requests f).length ≤ (calls a r).eval (Scales.mk d).P j.measure := by
  rw [run,Ticket.ask_trace,List.length_map]
  exact Completion.calls_bound _ _ _ _ _

theorem product :
    (((run hd ord s e).requests f).map Active.order).prod ≤ Nat.card j.cover.denote := by
  rw [run,Ticket.ask_product]
  exact (Completion.product _ _ _ _ _).trans
    (Nat.card_le_card_of_injective _ (whole j).project.range.subtype_injective)

theorem count :
    (((run hd ord s e).requests f).map Active.weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card j.cover.denote) :=
  Nat.le_log_of_pow_le (by decide) ((Active.threshold _).trans (product hd ord s e f))

theorem priced :
    (run hd ord s e).localCost f ≤ (price a b e r).eval (Scales.mk d).F j.measure := by
  rw [run,Ticket.ask_price]
  exact Completion.priced _ _ _ _ _

end Whole
end GI.Faithful.Ordinary.Elementary.Completion
