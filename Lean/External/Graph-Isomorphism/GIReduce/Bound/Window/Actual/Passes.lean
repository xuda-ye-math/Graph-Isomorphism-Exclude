module

public import GIReduce.Bound.Faithful
public import GIReduce.Bound.Window.Actual.Charge

@[expose] public section

/-!
# Faithful recursion with one uniform direct path

The two structural dialogues are unchanged. Every direct branch,
including degree zero and one and every rejected candidate, invokes
the same full-window solver. Its actual local charge enters the tree.
No test for containment or for affordable enumeration is run by this
direct path.
-/

namespace GI.Faithful.Window.Actual

variable {p : Parameters} {d c : ℕ} (S : GI.Faithful.Services p d) (L : Solver) (e : ℕ)

def power (p : Parameters) (c e : ℕ) :=
  max (Window.exponent p.fallback c e) p.price.work.param

def passes : TwoPass (p.presentation d) (fun x => x.toInternal.Reply) Internal.Reply where
  trivial x _ := Window.apply L e x
  small x _ := Window.apply L e x
  cut := S.cut.expand
  trivialTop := S.ordinary.reduction S.projection

abbrev driver : Driver (layout d) (fun x => x.Reply) := (passes S L e).stage.driver

abbrev solve (x : Input d) : Result x.Reply := (driver S L e).solve x

theorem passes_correct (hcut : S.cut.Correct) (hord : S.ordinary.Correct)
    (hproj : S.projection.Correct) (hl : L.Correct) :
    (passes S L e).Correct (fun x => x.toInternal.Good) Internal.Good where
  trivial x _ := Window.correct L e x hl
  small x _ := Window.correct L e x hl
  cut := hcut
  trivialTop j f := S.ordinary.correct S.projection j f hord hproj

theorem within_ceiling {k : ℕ} (x : Input d) (hd : 5 ≤ d) (hp : L.Priced c)
    (hs : x.degree ≤ ceiling d k) :
    (Window.apply L e x).2 ≤ (Scales.mk d).F ^ Window.exponent k c e :=
  (Window.priced L e x hp hd hs).trans (Nat.pow_le_pow_left (Scales.mk d).W_le_F _)

theorem passes_priced (hd : 5 ≤ d) (hcut : S.cut.Priced) (hord : S.ordinary.Priced)
    (hproj : S.projection.Correct) (hp : S.projection.Priced p.layers) (hl : L.Priced c) :
    (passes S L e).Priced p.first p.secondPrice (Window.exponent p.fallback c e) where
  trivial x hs := within_ceiling L e x hd hl
    (hs.trans (Nat.one_le_pow _ _ (Scales.mk d).P_pos))
  small x hs := within_ceiling L e x hd hl hs
  cut := hcut
  trivialTop j f := S.ordinary.priced S.projection j f hd hord hproj hp

theorem correct (h : S.Correct) (hl : L.Correct) (x : Input d) :
    x.Good (solve S L e x).answer :=
  (passes S L e).solve_correct (passes_correct S L e h.cut h.ordinary h.projection hl) x

theorem driver_priced (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (hl : L.Priced c) :
    (driver S L e).Priced p.price.calls.param p.price.calls.size
      (power p c e) (max p.price.work.size p.branch + 1) :=
  (passes S L e).stage.driver_priced ((passes S L e).stage_priced (show 2 ≤ d by omega)
    (passes_priced S L e hd hp.cut hp.ordinary h.projection hp.projection hl))

theorem branches (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (hl : L.Priced c) (x : Input d) :
    (solve S L e x).tree.Branches (Scales.mk d).P p.price.calls.param p.price.calls.size :=
  ((driver S L e).accounting (driver_priced S L e hd h hp hl) x).1

theorem cost (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (hl : L.Priced c) (x : Input d) :
    (solve S L e x).tree.cost ≤ Budget 1 (power p c e) p.b x.degree d :=
  (driver S L e).cost_bound (driver_priced S L e hd h hp hl) x

/-- On the direct exits the driver terminates without pushing a child frame. -/
theorem step_small (x : Input d) (hs : x.degree ≤ 1 ∨ x.degree + 2 ≤ (Scales.mk d).P) :
    (driver S L e).step x =
      .charge (Window.apply L e x).2 (.done (Window.apply L e x).1) := by
  unfold driver Stage.driver
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact False.elim (hs.elim ‹¬(layout d).degree x ≤ 1›
      ‹¬(layout d).degree x + 2 ≤ (layout d).sc.P›)

/-- This is an exact equality for both the returned packet and its price. -/
theorem solve_small (x : Input d) (hs : x.degree ≤ 1 ∨ x.degree + 2 ≤ (Scales.mk d).P) :
    ((solve S L e x).answer, (solve S L e x).tree.cost) = Window.apply L e x := by
  unfold solve
  rw [Driver.answer_eq, Driver.cost_eq, step_small S L e x hs]
  simp only [Query.run, Query.requests, Query.localCost, List.map_nil, List.sum_nil, Nat.add_zero]

theorem resolve_rejected (x : Input d) (hs : 1 < x.degree) (hp : (Scales.mk d).P < x.degree + 2)
    (y : (p.presentation d).Proposed x)
    (hy : route (Scales.mk d).P x.degree y.val.degree ≠ .recurse) :
    (passes S L e).stage.resolve x hs hp y =
      .charge (Window.apply L e y.val).2 (.done (Window.apply L e y.val).1) := by
  unfold Stage.resolve
  split
  · rename_i h
    exact False.elim (hy h)
  · rfl

theorem expand_eq (x : Input d) (hs : 1 < x.degree) (hp : (Scales.mk d).P < x.degree + 2) :
    (passes S L e).stage.expand x hs hp = S.passes.stage.expand x hs hp := rfl

end GI.Faithful.Window.Actual
