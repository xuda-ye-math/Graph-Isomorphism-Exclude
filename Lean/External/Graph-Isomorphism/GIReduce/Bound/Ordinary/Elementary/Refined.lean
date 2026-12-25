module

public import GIReduce.Bound.Ordinary.Elementary.ResolveCost

@[expose] public section

/-!
# Complete path with only active affine calls

The forward path is unchanged. Substitution at its top-only
equations can discard vector charges, but cannot increase their
product. The only vector routine used on those tops is transport
of a nonzero pair on a simple module.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Refined

open GI.Bound GI.Tables

variable {d a b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u v : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.Principal F hd q c.index)

def run : Active.Tree F hd q c.index j.Reply :=
  (perform he s e h).substitute (Ticket.resolve he s aut A)

variable (f : Active.Answers F hd q c.index)

theorem correct (hA : Ticket.Correct A f)
    (hf : ∀ y ∈ (run he s e h aut A).requests f, y.Good (f y)) :
    j.Good ((run he s e h aut A).run f) := by
  rw [run,Query.run_substitute]
  rw [run,Query.requests_substitute] at hf
  apply Completion.correct
  intro x hx
  exact Ticket.resolve_good he s aut A f hA x
    fun y hy => hf y (List.mem_flatMap.mpr ⟨x,hx,hy⟩)

theorem product :
    (((run he s e h aut A).requests f).map Active.order).prod ≤ Nat.card F.project.range :=
  (Ticket.sub_product he s aut A f _).trans (Completion.product he s e h _)

theorem count :
    (((run he s e h aut A).requests f).map Active.weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card F.project.range) :=
  Nat.le_log_of_pow_le (by decide) ((Active.threshold _).trans (product he s e h aut A f))

def work (a b e : ℕ) (r : Rates) (u : Monomial) :=
  (price a b e r).plus ((calls a r).asWork.product (Ticket.work a r u))

def visits (a : ℕ) (r : Rates) (v : Monomial) := (calls a r).product (Ticket.calls r v)

theorem priced (hA : Ticket.Priced A f u v) :
    (run he s e h aut A).localCost f ≤ (work a b e r u).eval (Scales.mk d).F j.measure ∧
    ((run he s e h aut A).requests f).length ≤ (visits a r v).eval (Scales.mk d).P j.measure := by
  let p := perform he s e h
  let z := Query.induced (Ticket.resolve he s aut A) f
  have hw := Completion.priced he s e h z
  have hc := Completion.calls_bound he s e h z
  have hk := Ticket.resolve_priced he s aut A f hA
  rw [run,Query.localCost_substitute,Query.requests_substitute]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    rw [Monomial.product_eval]
    apply Nat.add_le_add hw
    apply le_trans (Query.map_sum_le _ _ _ (fun x _ => (hk x).1))
    exact Nat.mul_le_mul_right _ (hc.trans ((calls a r).work_eval (sc := Scales.mk d)
      ((by decide : 2 ≤ 5).trans hd) _))
  · rw [visits,Monomial.product_eval]
    apply le_trans (Query.flatMap_length_le _ _ _ (fun x _ => (hk x).2))
    exact Nat.mul_le_mul_right _ hc

end GI.Faithful.Ordinary.Elementary.Completion.Refined
