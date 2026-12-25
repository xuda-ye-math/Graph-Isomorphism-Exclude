module

public import GIReduce.Bound.Height.Paired.Service

@[expose] public section

/-!
# One checked diagonal comparison and its decoding

The validity condition refers only to the displayed finite test and
the decoding on correct answers. Width and prices hold on every
trace. The caller accounts for the local preparation and decoding
costs when composing the bounded sequence of comparisons.
-/

namespace GI.Faithful.Linked

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {d a t e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules} {G : Type} [Group G]

inductive Trial (F : Frame u) (a : ℕ) (G : Type) [Group G] (t : ℕ) where
  | empty
  | call {H Q : Type} [Group H] [Group Q] {m s k n : ℕ}
      (input : Paired d m s k n H Q) (data : input.Displayed F a)
      (left right : Perm n) (target : Numbered d t G) (decode : Answer H → Answer G)

namespace Trial

variable (z : Trial F a G t)

def Exact (Y : Set G) : Prop := by
  cases z with
  | empty => exact Y = ∅
  | call input _ left right _ decode =>
    exact input.test = true ∧ ∀ w, values w = input.B.equalizer left right → values (decode w) = Y

variable (ord : ExceptionalOrder.{0} d a) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d)

def solve : R.ShortProgram c (Answer G) := by
  cases z with
  | empty => exact .done none
  | call input data left right target decode =>
    exact (input.checked ord scope U data T left right).bind fun w =>
      .done (Tables.shrink target (decode w))

variable (f : R.ShortAnswers c)

theorem short : Tables.Compact t ((z.solve ord scope U T).run f) := by
  cases z with
  | empty => exact fun _ h => by contradiction
  | call input data left right target decode =>
    rw [solve,Query.run_bind]
    exact Tables.shrink_compact target _

theorem solve_exact {Y : Set G} (h : z.Exact Y) (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (z.solve ord scope U T).requests f, y.val.Good (f y)) :
    values ((z.solve ord scope U T).run f) = Y := by
  cases z with
  | empty => exact (show Y = ∅ from h).symm
  | call input data left right target decode =>
    rw [solve,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [solve,Query.run_bind]
    exact (Tables.shrink_exact target _).trans
      (h.2 _ (input.checked_exact ord scope U data T left right f h.1 ht hp hf))

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    (z.solve ord scope U T).localCost f ≤
      (Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure ∧
    ((z.solve ord scope U T).requests f).length ≤
      (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure := by
  cases z with
  | empty => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | call input data left right target decode =>
    rw [solve,Query.localCost_bind,Query.localCost,add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    exact input.checked_priced ord scope U data T left right f hd hp

end Trial
end GI.Faithful.Linked
