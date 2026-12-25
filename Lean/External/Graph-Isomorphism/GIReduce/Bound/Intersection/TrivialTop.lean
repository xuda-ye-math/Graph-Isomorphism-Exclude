module

public import GIReduce.Bound.Intersection.Resolve

@[expose] public section

/-!
# I4. The trivial-top reduction to faithful domains

Only the structural reduction to short requests is external. Each actual
request is resolved using its own projection of small index. The charged
length for a recursive input is bounded both here and in its own degree.
-/

namespace GI.Faithful

open GI.Bound

structure TrivialTop (p : Parameters) (d : ℕ) where
  expand (j : Internal d) : Query (fun r : p.Request j => r.val.Reply) j.Reply

namespace TrivialTop

variable {p : Parameters} {d : ℕ} (T : TrivialTop p d)

def Correct : Prop :=
  ∀ (j : Internal d) (f : ∀ r : p.Request j, r.val.Reply),
    (∀ r ∈ (T.expand j).requests f, r.val.Good (f r)) →
      j.Good ((T.expand j).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (f : ∀ r : p.Request j, r.val.Reply),
    Query.Within (fun r => r.val.measure) f (T.expand j)
      (p.second.limits (Scales.mk d) j.measure)

theorem price_max (h : T.Priced) (j : Internal d) (f : ∀ r : p.Request j, r.val.Reply) :
    Query.Within (p.size j) f (T.expand j)
      (p.expanded.limits (Scales.mk d) j.measure) := by
  obtain ⟨hw, hc, hb⟩ := h j f
  refine ⟨hw, hc, ?_⟩
  intro r hr
  let sc := Scales.mk d
  have hn : 2 ≤ j.measure := le_trans (by decide) j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ sc.P_pos hn)
  have he : Monomial.eval ⟨0, 1⟩ sc.P j.measure = j.measure := by simp [Monomial.eval]
  rw [he]
  exact max_le (Nat.le_add_left _ _) (le_trans (hb r hr) (Nat.le_add_right _ _))

variable (S : Projection d p.index) (j : Internal d) (f : ∀ y, p.ProposedReply j y)

def reduction : Query (p.ProposedReply j) j.Reply :=
  (T.expand j).substitute (p.resolve S j)

theorem correct (ht : T.Correct) (hs : S.Correct)
    (hf : ∀ y ∈ (T.reduction S j).requests f, y.val.Good (f y)) :
    j.Good ((T.reduction S j).run f) := by
  rw [reduction, Query.run_substitute]
  apply ht
  intro r hr
  apply p.resolve_correct S j r f hs
  intro y hy
  apply hf y
  rw [reduction, Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨r, hr, hy⟩

theorem priced (hd : 5 ≤ d) (ht : T.Priced) (hs : S.Correct) (hp : S.Priced p.layers) :
    Query.Within (fun y => y.val.measure) f (T.reduction S j)
      (p.secondPrice.limits (Scales.mk d) j.measure) := by
  apply Prices.within_substitute (show 2 ≤ d by omega) (le_trans (by decide) j.min_measure)
    (T.price_max ht j _)
  exact fun r _ => p.resolve_priced S j r f hd hs hp

/-- The projection test never increases the number of recursive candidates. -/
theorem calls_le :
    ((T.reduction S j).requests f).length ≤
      ((T.expand j).requests (Query.induced (p.resolve S j) f)).length := by
  rw [reduction, Query.requests_substitute]
  apply le_trans (Query.flatMap_length_le _ _ 1 _) (Nat.mul_one _).le
  intro r _
  exact (p.diagonal_cost j r f
    (S.solve _ _ (p.projection_allowed j r)).1).2.1

end TrivialTop

end GI.Faithful
