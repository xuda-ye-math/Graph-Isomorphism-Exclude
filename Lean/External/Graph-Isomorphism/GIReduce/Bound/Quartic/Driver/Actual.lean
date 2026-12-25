module

public import GIReduce.Bound.Quartic.Driver.Resolve

@[expose] public section

/-!
# Uniform charged intersection from the two structural services

The first pass receives the compressed parent. The ordinary reduction
on trivial top receives only the intermediate presentation. The driver
constructs the projection test, the diagonal request, the restoration,
the direct exits and the recursive dispatch.
-/

namespace GI.Quartic

open GI.Bound GI.Faithful

structure TrivialTop (p : Parameters) (d : ℕ) where
  expand (j : Internal d) : Query (fun r : Request p j => r.val.Reply) j.Reply

variable {p : Parameters} {d : ℕ}

namespace TrivialTop

variable (T : Quartic.TrivialTop p d)

def Correct : Prop :=
  ∀ (j : Internal d) (f : ∀ r : Request p j, r.val.Reply),
    (∀ r ∈ (T.expand j).requests f, r.val.Good (f r)) →
      j.Good ((T.expand j).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (f : ∀ r : Request p j, r.val.Reply),
    Query.Within (fun r => r.val.measure) f (T.expand j) (limits p.second d j.measure)

theorem price_max (h : T.Priced) (j : Internal d) (f : ∀ r : Request p j, r.val.Reply) :
    Query.Within (localSize j) f (T.expand j) (limits p.expanded d j.measure) := by
  obtain ⟨hw, hc, hb⟩ := h j f
  refine ⟨hw, hc, ?_⟩
  intro r hr
  have hn : 2 ≤ j.measure := le_trans (by decide) j.min_measure
  apply le_trans _ (Monomial.plus_eval _ _ (request_pos d) hn)
  have he : Monomial.eval ⟨0, 1⟩ (requestScale d) j.measure = j.measure := by
    simp [Monomial.eval]
  rw [he]
  exact max_le (Nat.le_add_left _ _) ((hb r hr).trans (Nat.le_add_right _ _))

variable (hd : 5 ≤ d) (S : Projection d p.index) (j : Internal d) (f : ∀ y, ProposedReply p j y)

def reduction : Query (ProposedReply p j) j.Reply :=
  (T.expand j).substitute (resolve hd S j)

theorem correct (ht : T.Correct) (hs : S.Correct)
    (hf : ∀ y ∈ (T.reduction hd S j).requests f, y.val.Good (f y)) :
    j.Good ((T.reduction hd S j).run f) := by
  rw [reduction, Query.run_substitute]
  apply ht
  intro r hr
  apply resolve_correct hd S j r f hs
  intro y hy
  apply hf y
  rw [reduction, Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨r, hr, hy⟩

theorem priced (ht : T.Priced) (hs : S.Correct) (hp : ProjectionPriced S p.layers) :
    Query.Within (fun y => y.val.measure) f (T.reduction hd S j) (limits p.secondPrice d j.measure) := by
  apply within_substitute (le_trans (by decide) j.min_measure) (T.price_max ht j _)
  exact fun r _ => resolve_priced hd S j r f hs hp

theorem calls_le :
    ((T.reduction hd S j).requests f).length ≤
      ((T.expand j).requests (Query.induced (resolve hd S j) f)).length := by
  rw [reduction, Query.requests_substitute]
  apply le_trans (Query.flatMap_length_le _ _ 1 _) (Nat.mul_one _).le
  intro r _
  exact (diagonal_cost hd j r f (S.solve _ _ (projection_allowed j r)).1).2.1

end TrivialTop

structure Services (p : Parameters) (d : ℕ) where
  cut : Quartic.Cut p d
  ordinary : Quartic.TrivialTop p d
  projection : Projection d p.index

namespace Services

variable (S : Quartic.Services p d) (hd : 5 ≤ d)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct
  projection : S.projection.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  projection : ProjectionPriced S.projection p.layers

def passes : Passes p d where
  cut := S.cut
  trivialTop := S.ordinary.reduction hd S.projection

theorem passes_correct (h : S.Correct) : (S.passes hd).Correct where
  cut := h.cut
  trivialTop j f := S.ordinary.correct hd S.projection j f h.ordinary h.projection

theorem passes_priced (hs : S.projection.Correct) (h : S.Priced) : (S.passes hd).Priced where
  cut := h.cut
  trivialTop j f := S.ordinary.priced hd S.projection j f h.ordinary hs h.projection

theorem expansion_correct (h : S.Correct) : ((S.passes hd).expansion hd).Correct :=
  (S.passes hd).correct hd (S.passes_correct hd h)

theorem expansion_priced (hs : S.projection.Correct) (h : S.Priced) :
    ((S.passes hd).expansion hd).Priced :=
  (S.passes hd).priced hd (S.passes_priced hd hs h)

variable (e : ℕ)

def solve (x : Faithful.Input d) : Result x.Reply :=
  (((S.passes hd).expansion hd).driver e hd).solve x

theorem correct (h : S.Correct) (x : Faithful.Input d) : x.Good (S.solve hd e x).answer :=
  ((S.passes hd).expansion hd).correct e hd (S.expansion_correct hd h) x

theorem branches (hs : S.projection.Correct) (h : S.Priced) (x : Faithful.Input d) :
    (S.solve hd e x).tree.Branches (requestScale d) p.price.calls.param p.price.calls.size :=
  ((S.passes hd).expansion hd).branches e hd (S.expansion_priced hd hs h) x

theorem cost (hs : S.projection.Correct) (h : S.Priced) (x : Faithful.Input d) :
    (S.solve hd e x).tree.cost ≤ QuarticBudget 1 (power p e) p.b x.degree d :=
  ((S.passes hd).expansion hd).cost e hd (S.expansion_priced hd hs h) x

end Services

/-- Both exponents are chosen before the group parameter and input.
Each branch uses the quartic request threshold, including below the root. -/
theorem faithful_of_pass (p : Parameters) (e : ℕ)
    (services : ∀ d, 5 ≤ d → Quartic.Services p d)
    (correct : ∀ d hd, (services d hd).Correct)
    (priced : ∀ d hd, (services d hd).Priced) :
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d),
      let r := (services d hd).solve hd e x
      x.Good r.answer ∧
      (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧
      r.tree.Branches (requestScale d) p.price.calls.param p.price.calls.size ∧
      r.tree.cost ≤ QuarticBudget 1 a b x.degree d := by
  refine ⟨power p e, p.b, ?_⟩
  intro d hd x
  let S := services d hd
  have h := S.correct hd e (correct d hd) x
  exact ⟨h, x.none_iff _ h, (((S.passes hd).expansion hd).driver e hd).degree_eq x,
    S.branches hd e (correct d hd).projection (priced d hd) x,
    S.cost hd e (correct d hd).projection (priced d hd) x⟩

end GI.Quartic
