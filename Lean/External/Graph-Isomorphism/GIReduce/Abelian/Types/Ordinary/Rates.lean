module

public import GIReduce.Abelian.Types.Ordinary.Raised

@[expose] public section

/-!
# Rates for the raised principal controller

The support charges only the available top. The homogeneous and
preliminary addresses have their own recursive ledgers. The shared
scope exponent also covers the temporary copied presentation.
-/

namespace GI.Faithful.Ordinary.Elementary.LinearSolver

open GI.Bound GI.Tables GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j u : Internal d}

def localRules (r : Rates) : Rules where
  prices := ⟨equationWork r,calls r,Matching.bits r Available.extent⟩
  ambient := ⟨0,0⟩
  base := Matching.base r Available.extent
  index := 0

theorem support (r : Rates) (j : Internal d) :
    Matching.Support (localRules r) r Available.extent j := ⟨le_rfl,le_rfl⟩

def rate (t : Raised.Plan) :=
  Raised.TopService.budget (localRules t.rates) (OrbitSolver.domain t) t.depth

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

theorem charge (hd : 5 ≤ d)
    (hu : u.measure ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure) :
    (equationWork t.rates).eval (Scales.mk d).F u.measure ≤
        t.other.prices.work.eval (Scales.mk d).F j.measure ∧
    (LinearSolver.calls t.rates).eval (Scales.mk d).P u.measure ≤
        t.other.prices.calls.eval (Scales.mk d).P j.measure := by
  constructor
  · apply le_trans _ g.work
    change _ ≤ ((equationWork t.rates).substitute (OrbitSolver.domain t).asWork).eval _ _
    rw [Monomial.substitute_eval]
    exact Monomial.mono_size _ _ (hu.trans ((OrbitSolver.domain t).work_eval (sc := Scales.mk d)
      ((by decide : 2 ≤ 5).trans hd) _))
  apply le_trans _ g.calls
  change _ ≤ ((LinearSolver.calls t.rates).substitute (OrbitSolver.domain t)).eval _ _
  rw [Monomial.substitute_eval]
  exact Monomial.mono_size _ _ hu

end Grant

end GI.Faithful.Ordinary.Elementary.LinearSolver
