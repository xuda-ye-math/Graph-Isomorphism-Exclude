module

public import GIReduce.Table.Fixed.Power.Presentation

@[expose] public section

/-!
# Returning questions to the original presentation

A polynomial increase of packet size changes the permissible auxiliary
degree only by a polynomial in P and 1 + log N. Reindex every internal
question by that proof. Its group, cosets, and response type stay the
same. Requests are forwarded one for one, with no extra query charge.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound GI.Tables.PrimitiveCost

def scale (r : Rates) (e : ℕ) := (PrimitiveCost.scale r 0).substitute (polynomial e)

def rates (r : Rates) (e : ℕ) : Rates :=
  let m := polynomial e
  let a := scale r e
  { r with localPrice := ⟨power a 63, power a 61, power a 13⟩
           auxiliary := r.auxiliary.substitute ⟨m.param + m.size + 1,1⟩ }

variable {G α : Type} [Group G] {s d : ℕ} (R : Numbered d s G) {R' : Numbered d s G}
    (r : Rates) (t : Tables.Input G) (e : ℕ)
    (h : t.measure R' ≤ (polynomial e).eval (Scales.mk d).P (t.measure R))

def forward (q : r.Request R' t) : (rates r e).Request R t := by
  refine ⟨q.val,q.property.trans ?_⟩
  rw [rates,Monomial.substitute_eval]
  apply r.auxiliary.mono_size
  simp only [Monomial.eval,Nat.pow_one]
  exact Monomial.log_substitute _ _ h

def ask (q : r.Request R' t) : Cmd R (rates r e) t q.val.Reply :=
  .ask (forward R r t e h q) .done

def resize (program : Cmd R' r t α) : Cmd R (rates r e) t α :=
  program.substitute (ask R r t e h)

variable (program : Cmd R' r t α) (f : Replies R (rates r e) t)

def induced : Replies R' r t := Query.induced (ask R r t e h) f

theorem resize_run :
    (resize R r t e h program).run f = program.run (induced R r t e h f) :=
  Query.run_substitute _ _ _

theorem resize_requests :
    (resize R r t e h program).requests f =
      (program.requests (induced R r t e h f)).map (forward R r t e h) := by
  rw [resize,Query.requests_substitute]
  unfold induced
  generalize program.requests (Query.induced (ask R r t e h) f) = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons]
    change _ :: _ = _ :: _
    exact congrArg (_ :: ·) ih

theorem resize_cost :
    (resize R r t e h program).localCost f = program.localCost (induced R r t e h f) := by
  rw [resize,Query.localCost_substitute]
  have he (q : r.Request R' t) : (ask R r t e h q).localCost f = 0 := rfl
  simp only [he,List.map_const',List.sum_replicate,smul_zero,Nat.add_zero,induced]

theorem resize_valid (hv : Valid f (resize R r t e h program)) :
    Valid (induced R r t e h f) program := by
  rw [Valid,resize_requests] at hv
  exact fun q hq => hv _ (List.mem_map_of_mem hq)

theorem resize_within {b : Query.Limits} (hm : ∀ q : Question d G, q.measure R ≤ q.measure R')
    (hb : Query.Within (fun q => q.val.measure R') (induced R r t e h f) program b) :
    Query.Within (fun q => q.val.measure R) f (resize R r t e h program) b := by
  rw [Query.Within,resize_requests,resize_cost,List.length_map]
  refine ⟨hb.1,hb.2.1,?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  exact (hm q.val).trans (hb.2.2 q hq)

end GI.Tables.Fixed.Power
