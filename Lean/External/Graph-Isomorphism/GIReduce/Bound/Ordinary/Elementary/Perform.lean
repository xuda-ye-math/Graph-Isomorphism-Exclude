module

public import GIReduce.Bound.Ordinary.Elementary.Target

@[expose] public section

/-!
# A complete mixed dialogue on an affordable endpoint

One upper question starts a reverse pass with two kinds of calls.
The work includes the forward search and the reverse pass. The
product of all vector orders is bounded by the order of the denoted
kernel, regardless of the ordinary and affine answers supplied.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)

def ticket : F.Request q := ⟨_,allowed F hd c ord s h⟩

def perform : Ticket.Tree F hd q c.index j.Reply :=
  .charge (survey e (start F hd c ord)) <|
    .ask (.ordinary (ticket s h)) fun z =>
      .charge (responseFee F hd c ord e) <|
        (walk he s e (start F hd c ord) (resume F hd c ord z)).bind fun y =>
          .done (j.recoverSingle hd ((j.single hd).finishPairs y))

variable (f : Ticket.Answers F hd q c.index)

theorem trace :
    (perform he s e h).requests f = Ticket.ordinary (ticket s h) ::
      (walk he s e (start F hd c ord)
        (resume F hd c ord (f (.ordinary (ticket s h))))).requests f := by
  simp only [perform,Query.requests,Query.requests_bind,List.append_nil]

theorem correct (hf : ∀ u ∈ (perform he s e h).requests f, u.Good (f u)) :
    j.Good ((perform he s e h).run f) := by
  rw [trace] at hf
  simp only [perform,Query.run,Query.run_bind]
  apply j.recoverSingle_good hd
  refine ((j.single hd).finish_valid _ ?_).1
  exact walk_valid he s e (start F hd c ord) _ f
    (resume_short F hd c ord _)
    (resume_valid F hd c ord _ (hf _ (List.mem_cons_self ..)))
    (fun u hu => hf u (List.mem_cons_of_mem _ hu))

theorem product :
    (((perform he s e h).requests f).map Ticket.order).prod ≤ Nat.card F.project.range := by
  rw [trace,List.map_cons,List.prod_cons,Ticket.order,Nat.one_mul,← F.width hd]
  let B := Slice.start (j.single hd).J
  let P := start F hd c ord
  rw [B.width_eq (F.goal hd) F.full]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B.group))
  rw [B.card_mul (F.goal hd) F.full]
  exact (walk_fit he s e P (resume F hd c ord (f (.ordinary (ticket s h)))) f).trans (Subgroup.card_le_of_le P.contained)

def calls (a : ℕ) (r : Rates) :=
  (Layers.triple.product (branchCalls a r)).plus ⟨0,0⟩

theorem calls_bound :
    ((perform he s e h).requests f).length ≤ (calls a r).eval (Scales.mk d).P j.measure := by
  rw [trace,List.length_cons]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.product_eval,Layers.triple_eval]
  refine Nat.add_le_add ?_ (by simp [Monomial.eval])
  exact (walk_calls he s e (start F hd c ord) _ f (resume_short F hd c ord _)).trans
    (Nat.mul_le_mul_right _ (round_bound _))

def price (a b e : ℕ) (r : Rates) :=
  (Layers.triple.product (Matching.scanPrice a e)).plus
    ((reading e).plus (Layers.triple.product (roundPrice a b e r)))

theorem priced :
    (perform he s e h).localCost f ≤ (price a b e r).eval (Scales.mk d).F j.measure := by
  have hl := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [perform,Query.localCost,Query.localCost_bind,Nat.add_zero]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hl)
  rw [Monomial.product_eval,Layers.triple_eval]
  refine Nat.add_le_add ((survey_price s e (start F hd c ord)).trans
    (Nat.mul_le_mul_right _ (round_bound _))) ?_
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hl)
  apply Nat.add_le_add (response_price F hd c ord e)
  rw [Monomial.product_eval,Layers.triple_eval]
  exact (walk_price he s e (start F hd c ord) _ f (resume_short F hd c ord _)).trans
    (Nat.mul_le_mul_right _ (round_bound _))

end GI.Faithful.Ordinary.Elementary.Completion
