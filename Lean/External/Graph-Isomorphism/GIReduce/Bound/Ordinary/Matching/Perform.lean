module

public import GIReduce.Bound.Ordinary.Matching.Target
public import GIReduce.Bound.Ordinary.Layers.Perform

@[expose] public section

/-!
# A complete ordinary dialogue on a successful extended path

After one upper question the descent uses independent diagonal
requests and whole table reductions. All actual calls count.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    (s : Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)

def ticket : F.Request q := ⟨_,allowed F hd c ord s h⟩

def perform : Layers.Dialogue F q j.Reply :=
  .ask (ticket s h) fun z =>
    .charge (responseFee F hd c ord e) <|
      (walk s e (start F hd c ord) (resume F hd c ord z)).bind fun y =>
        .done (j.recoverSingle hd ((j.single hd).finishPairs y))

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem trace :
    (perform s e h).requests f = ticket s h ::
      (walk s e (start F hd c ord) (resume F hd c ord (f (ticket s h)))).requests f := by
  simp only [perform,Query.requests,Query.requests_bind,List.append_nil]

theorem correct (hf : ∀ u ∈ (perform s e h).requests f, u.val.Good (f u)) :
    j.Good ((perform s e h).run f) := by
  rw [trace] at hf
  simp only [perform,Query.run,Query.run_bind]
  apply j.recoverSingle_good hd
  refine ((j.single hd).finish_valid _ ?_).1
  exact walk_valid s e (start F hd c ord) _ f
    (resume_short F hd c ord _)
    (resume_valid F hd c ord _ (hf _ (List.mem_cons_self ..)))
    (fun u hu => hf u (List.mem_cons_of_mem _ hu))

def returnCalls (a : ℕ) (r : Rates) :=
  (Layers.triple.product (branchCalls a r)).plus ⟨0,0⟩

theorem calls_bound :
    ((perform s e h).requests f).length ≤ (returnCalls a r).eval (Scales.mk d).P j.measure := by
  rw [trace,List.length_cons]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.product_eval,Layers.triple_eval]
  refine Nat.add_le_add ?_ (by simp [Monomial.eval])
  exact (walk_calls s e (start F hd c ord) _ f (resume_short F hd c ord _)).trans
    (Nat.mul_le_mul_right _ (round_bound ord _))

def returnCost (a b e : ℕ) (r : Rates) := (reading e).plus (Layers.triple.product (roundPrice a b e r))

theorem priced :
    (perform s e h).localCost f ≤ (returnCost a b e r).eval (Scales.mk d).F j.measure := by
  simp only [perform,Query.localCost,Query.localCost_bind,Nat.add_zero]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  apply Nat.add_le_add (response_price F hd c ord e)
  rw [Monomial.product_eval,Layers.triple_eval]
  exact (walk_price s e (start F hd c ord) _ f (resume_short F hd c ord _)).trans
    (Nat.mul_le_mul_right _ (round_bound ord _))

end GI.Faithful.Ordinary.Matching
