module

public import GITheory.FPT.Estimates
public import GIReduce.Bound.Ordinary.Nonprincipal.RaisedFragment
public import GIReduce.Bound.Ordinary.Nonprincipal.Tracked

@[expose] public section

/-!
# Fixed rates for the original and copied nonprincipal branches

One price table covers the interval check, local and projected
tables, normalization and restoration. Substitution for a temporary
copy precedes the unique substitution at the original root.
-/

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Faithful.Ordinary.Frame

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

noncomputable def classifiedExponent : ℕ := max 17408 ((2 * GI.CFSG.rootExponent)^2)

def localRules (r : Rates) (a : ℕ) : Rules where
  prices := ⟨equationWork r a,combinedCalls r a,bits r a⟩
  ambient := ⟨0,0⟩
  base := base r a
  index := 0

theorem localSupport (r : Rates) (a : ℕ) (j : Internal d) :
    Support (localRules r a) r a j := ⟨le_rfl,le_rfl⟩

def domain (t : Raised.Plan) := copySize.substitute t.domain

noncomputable def rate (t : Raised.Plan) :=
  Raised.TopService.budget (localRules t.rates classifiedExponent) (domain t) t.depth

structure Grant (t : Raised.Plan) (j : Internal d) : Prop where
  permit : RulesWithin j (rate t) t.other
  work : (rate t).prices.work.eval (Scales.mk d).F j.measure ≤
    t.other.prices.work.eval (Scales.mk d).F j.measure
  calls : (rate t).prices.calls.eval (Scales.mk d).P j.measure ≤
    t.other.prices.calls.eval (Scales.mk d).P j.measure

theorem grant (t : Raised.Plan) (q : Rules) (j : Internal d) :
    Grant {t with other := (rate t).pool q} j :=
  ⟨RulesWithin.left j (rate t) q,
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)),
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))⟩

namespace Grant

variable {t : Raised.Plan} (g : Grant t j)

include g

theorem enlarge (q : Rules) : Grant {t with other := t.other.pool q} j :=
  ⟨g.permit.trans (RulesWithin.left j t.other q),
    g.work.trans ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))),
    g.calls.trans ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
      ((by decide : 2 ≤ 16).trans j.min_measure)))⟩

theorem root : RulesWithin j (rate t) t.rules := g.permit.trans (t.other_within j)

theorem charge (hd : 5 ≤ d) (hu : u.measure ≤ (domain t).eval (Scales.mk d).P j.measure) :
    (equationWork t.rates classifiedExponent).eval (Scales.mk d).F u.measure ≤
        t.other.prices.work.eval (Scales.mk d).F j.measure ∧
    (combinedCalls t.rates classifiedExponent).eval (Scales.mk d).P u.measure ≤
        t.other.prices.calls.eval (Scales.mk d).P j.measure := by
  constructor
  · apply le_trans _ g.work
    change _ ≤ ((equationWork t.rates classifiedExponent).substitute (domain t).asWork).eval _ _
    rw [Monomial.substitute_eval]
    exact Monomial.mono_size _ _ (hu.trans ((domain t).work_eval (sc := Scales.mk d)
      ((by decide : 2 ≤ 5).trans hd) _))
  apply le_trans _ g.calls
  change _ ≤ ((combinedCalls t.rates classifiedExponent).substitute (domain t)).eval _ _
  rw [Monomial.substitute_eval]
  exact Monomial.mono_size _ _ hu

end Grant

end GI.Faithful.Ordinary.OrbitSolver
