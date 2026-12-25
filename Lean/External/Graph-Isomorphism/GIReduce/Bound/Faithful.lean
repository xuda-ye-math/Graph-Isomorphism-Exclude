module

public import GIReduce.Bound.Intersection.TrivialTop

@[expose] public section

/-!
# I4. Uniform faithful intersection from structural passes

The remaining dialogues are local. The first includes the cut and the
ordinary structural reduction, ending in explicit quotient requests with
separate length and log-order estimates. The second uses a trivial initial
top and ends in short requests. The other services concern only small
domains or a top projection of small cyclic index.

This theorem bounds the charged dialogue. Compiling the local computations
and implementing the remaining services within those charges are separate
obligations.
-/

namespace GI.Faithful

structure Cut (p : Parameters) (d : ℕ) where
  expand (x : Input d) : 1 < x.degree → (Scales.mk d).P < x.degree + 2 →
    Query (fun j : p.First x => j.val.Reply) x.Reply

namespace Cut

variable {p : Parameters} {d : ℕ} (C : Cut p d)

def Correct : Prop :=
  ∀ (x : Input d) hs hp (f : ∀ j : p.First x, j.val.Reply),
    (∀ j ∈ (C.expand x hs hp).requests f, j.val.Good (f j)) →
      x.Good ((C.expand x hs hp).run f)

def Priced : Prop :=
  ∀ (x : Input d) hs hp (f : ∀ j : p.First x, j.val.Reply),
    Query.Within (fun j => j.val.measure) f (C.expand x hs hp)
      (p.first.limits (Scales.mk d) (x.degree + 2))

end Cut

/-- Both uses of the structural reduction are exposed independently. -/
structure Services (p : Parameters) (d : ℕ) where
  cut : Cut p d
  ordinary : TrivialTop p d
  projection : Projection d p.index
  direct : Direct d p.fallback

namespace Services

variable {p : Parameters} {d : ℕ} (S : Services p d)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct
  projection : S.projection.Correct
  direct : S.direct.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  projection : S.projection.Priced p.layers
  direct : S.direct.Priced p.direct

def passes : TwoPass (p.presentation d) (fun x => x.toInternal.Reply) Internal.Reply where
  trivial x _ := (x.trivialReply, 1)
  small := S.direct.solve
  cut := S.cut.expand
  trivialTop := S.ordinary.reduction S.projection

theorem passes_correct (h : S.Correct) :
    S.passes.Correct (fun x => x.toInternal.Good) Internal.Good where
  trivial x hs := x.trivial_good hs
  small := S.direct.correct h.direct
  cut := h.cut
  trivialTop j f := S.ordinary.correct S.projection j f h.ordinary h.projection

theorem passes_priced (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) :
    S.passes.Priced p.first p.secondPrice p.directPower where
  trivial _ _ := Nat.one_le_pow _ _ (Scales.mk d).F_pos
  small := S.direct.priced hd hp.direct
  cut := hp.cut
  trivialTop j f := S.ordinary.priced S.projection j f hd hp.ordinary h.projection hp.projection

def solve (x : Input d) : Result x.Reply := S.passes.stage.driver.solve x

theorem correct (h : S.Correct) (x : Input d) : x.Good (S.solve x).answer :=
  S.passes.solve_correct (S.passes_correct h) x

theorem branches (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (x : Input d) :
    (S.solve x).tree.Branches (Scales.mk d).P p.price.calls.param p.price.calls.size :=
  (S.passes.stage.driver.accounting (S.passes.stage.driver_priced
    (S.passes.stage_priced (show 2 ≤ d by omega) (S.passes_priced hd h hp))) x).1

theorem cost (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (x : Input d) :
    (S.solve x).tree.cost ≤ Budget 1 p.a p.b x.degree d :=
  S.passes.cost_bound (show 2 ≤ d by omega) (S.passes_priced hd h hp) x

end Services

end GI.Faithful

namespace GI

open GI.Faithful

/-- Both polynomial exponents are uniform. Every child edge satisfies the
integer guard, and every success supplies the entire compressed coset. -/
theorem faithful_of_pass (p : Parameters) (services : ∀ d, 5 ≤ d → Services p d)
    (correct : ∀ d hd, (services d hd).Correct)
    (priced : ∀ d hd, (services d hd).Priced) :
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (x : Input d),
      let r := (services d hd).solve x
      x.Good r.answer ∧
      (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧
      r.tree.Branches (Scales.mk d).P p.price.calls.param p.price.calls.size ∧
      r.tree.cost ≤ Budget 1 a b x.degree d := by
  refine ⟨p.a, p.b, ?_⟩
  intro d hd x
  let S := services d hd
  have h := S.correct (correct d hd) x
  exact ⟨h, x.none_iff _ h, S.passes.stage.driver.degree_eq x,
    S.branches hd (correct d hd) (priced d hd) x,
    S.cost hd (correct d hd) (priced d hd) x⟩

end GI
