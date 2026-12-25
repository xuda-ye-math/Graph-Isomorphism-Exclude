module

public import GIReduce.Bound.Ordinary.Layers.Resume

@[expose] public section

/-!
# A complete ordinary dialogue on a successful layer path

There is one upper question. Each later question is a faithful
diagonal on a perfect layer with no top group. The combined number
of calls is bounded by the cube of the initial input length.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} (s : Access c q j a b) (e : ℕ) (h : Fits F hd c)

def ticket : F.Request q := ⟨_,allowed F hd c s h⟩

def perform : Dialogue F q j.Reply :=
  .ask (ticket s h) fun z =>
    .charge (responseFee F hd c e) <|
      (walk s e (start F hd c) (resume F hd c z)).bind fun y =>
        .done (j.recoverSingle hd ((j.single hd).finishPairs y))

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem trace :
    (perform s e h).requests f = ticket s h ::
      (walk s e (start F hd c) (resume F hd c (f (ticket s h)))).requests f := by
  simp only [perform,Query.requests,Query.requests_bind,List.append_nil]

theorem correct (hf : ∀ u ∈ (perform s e h).requests f, u.val.Good (f u)) :
    j.Good ((perform s e h).run f) := by
  rw [trace] at hf
  simp only [perform,Query.run,Query.run_bind]
  apply j.recoverSingle_good hd
  refine ((j.single hd).finish_valid _ ?_).1
  exact walk_valid s e (start F hd c) _ f
    (resume_valid F hd c _ (hf _ (List.mem_cons_self ..)))
    (fun u hu => hf u (List.mem_cons_of_mem _ hu))

theorem calls : ((perform s e h).requests f).length ≤ j.measure^3 := by
  rw [trace,List.length_cons]
  exact (walk_calls s e (start F hd c) _ f).trans (round_bound _)

def triple : Monomial := ⟨0,3⟩

theorem triple_eval (T N : ℕ) : triple.eval T N = N^3 := by simp [triple,Monomial.eval]

def returnCost (a b e : ℕ) := (reading e).plus (triple.product (roundPrice a b e))

theorem priced :
    (perform s e h).localCost f ≤ (returnCost a b e).eval (Scales.mk d).F j.measure := by
  simp only [perform,Query.localCost,Query.localCost_bind,Nat.add_zero]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  apply Nat.add_le_add (response_price F hd c e)
  rw [Monomial.product_eval,triple_eval]
  exact (walk_price s e (start F hd c) _ f (resume_short F hd c _)).trans
    (Nat.mul_le_mul_right _ (round_bound _))

end GI.Faithful.Ordinary.Layers
