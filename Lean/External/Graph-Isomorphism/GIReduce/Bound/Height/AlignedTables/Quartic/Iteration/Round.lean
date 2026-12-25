module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Loop
public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Progress
public import GIReduce.Bound.Height.AlignedTables.Trial

@[expose] public section

/-!
# A pair of priced comparisons on a common packet

Each comparison pays an additional local fee for preparing the test and
decoding the reply. The next packet is rebuilt with a short generator list
even when the two replies are inconsistent.
-/

namespace GI.Faithful.Linked.Iteration

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n a e : ℕ}
    {x : Presented d m s k n G Q} {j i : Internal d} {R : Frame j} {F : Frame i}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (A B : x.Side) (u : Perm n)

def decision : A.Turn B u → Sum (Option (A.Ready B u)) (A.Packet B u)
  | .reject => .inl none
  | .finish l => .inl (some l)
  | .restart v => .inr v

variable [DecidableEq Q]
    (first second : A.Packet B u → Trial F a (A.Product B) ((s+n)+(s+n)))
    (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)

def round (z : A.Packet B u) :
    R.ShortProgram c (Sum (Option (A.Ready B u)) (A.Packet B u)) :=
  .charge fee (((first z).solve ord scope U T).bind fun l =>
    .charge fee (((second z).solve ord scope U T).bind fun v =>
      .done (decision A B u (z.turn l v))))

variable (z : A.Packet B u) (f : R.ShortAnswers c)

theorem round_price (hd : 5 ≤ d) (hp : T.Priced) :
    (round A B u first second ord scope U T fee z).localCost f ≤
      2 * ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure + fee) ∧
    ((round A B u first second ord scope U T fee z).requests f).length ≤
      2 * (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure := by
  obtain ⟨hl,hk⟩ := (first z).priced ord scope U T f hd hp
  obtain ⟨hr,hy⟩ := (second z).priced ord scope U T f hd hp
  simp only [round, Query.localCost, Query.localCost_bind, Query.requests, Query.requests_bind,
    List.append_nil,List.length_append,add_zero]
  constructor <;> omega

variable [Finite G] [Finite Q] {Φ : ℝ} (J : A.Join B Φ)

theorem round_exact (hl : (first z).Exact (J.firstSet z.value))
    (hr : (second z).Exact (J.secondSet z.value))
    (ht : T.Correct) (hp : T.Priced) (hz : J.expanded u ⊆ z.value.solutions)
    (hf : ValidShort f (round A B u first second ord scope U T fee z)) :
    match (round A B u first second ord scope U T fee z).run f with
    | .inl v => J.Concludes v
    | .inr t => J.expanded u ⊆ t.value.solutions ∧ t.height < z.height := by
  simp only [ValidShort,round,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hv := J.turn_advances z hz _ _
    ((first z).solve_exact ord scope U T f hl ht hp (fun y hy => hf y (List.mem_append_left _ hy)))
    ((second z).solve_exact ord scope U T f hr ht hp (fun y hy => hf y (List.mem_append_right _ hy)))
  simp only [round,Query.run,Query.run_bind]
  generalize z.turn _ _ = t at hv ⊢
  cases t <;> exact hv

end GI.Faithful.Linked.Iteration
