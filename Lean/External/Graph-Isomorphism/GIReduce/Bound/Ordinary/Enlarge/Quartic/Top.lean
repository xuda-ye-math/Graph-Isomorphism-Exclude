module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Core
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Interface

@[expose] public section

/-!
# Promoting top equations with a quartic local cost

The requests retain their old size, index and count estimates. Only
local work is re-evaluated. In particular, the size of a doubled frame
is substituted once and is independent of the cost of solving it.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Tasks

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan} {table q : Rules}

structure Bounds (t : Raised.Plan) (e : ℕ) (table q : Rules) : Prop
    extends Coverage t e table q where
  topWork : ∀ {d : ℕ} (j : Internal d), localWork (topRate t q) j ≤ localWork t.other j

namespace Bounds

private theorem left (j : Internal d) (c b : Rules) :
    localWork c j ≤ localWork (c.pool b) j :=
  (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (GI.Quartic.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))

private theorem right (j : Internal d) (c b : Rules) :
    localWork b j ≤ localWork (c.pool b) j :=
  (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ (GI.Quartic.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))

theorem extend (h : Bounds t e table q) (extra : Rules) :
    Bounds {t with other := t.other.pool extra} e table q where
  toCoverage := h.toCoverage.extend extra
  topWork j := (h.topWork j).trans (left j _ _)

theorem installed (t : Raised.Plan) (table q : Rules)
    (p : Mixed.Budget t e) (s : sparseExponent t.a 0 + 2 ≤ e) :
    Bounds (Coverage.install t table q) e table q where
  toCoverage := Coverage.installed t table q p s
  topWork j :=
    (right j (Raised.Late.tariff t table) (topRate t q)).trans
      ((right j (Coverage.activeRate t) _).trans (right j t.other _))

theorem plan (t : Raised.Plan) (table q : Rules) :
    Bounds (Coverage.plan t table q) (Coverage.width t) table q :=
  installed (Coverage.prepare t) table q (Mixed.prepared t (Nat.le_add_right _ 2)) le_rfl

end Bounds

/-- A local calculation on an exact presentation. Confinement is needed
for the full query, including continuations receiving invalid replies. -/
abbrev ConfinedEquations (hd : 5 ≤ d) (k : ℕ) (q : Rules) :=
  ∀ {u : Internal d} (F : Frame u), F.Exact →
    {D : EquationTop F hd k q q.prices.work q.prices.calls //
      ∀ x z, Raised.TopService.Confined (D.run x z)}

open Raised.TopService in
def promoteTop (h : Bounds t e table q) (scope : R.Raised F (copySize.substitute t.domain) t.depth)
    (D : EquationTop F hd k q q.prices.work q.prices.calls)
    (inside : ∀ x z, Confined (D.run x z)) :
    Raised.TopService R F t.rules hd k (localWork t.other j) (localCalls t.other j) where
  run x z :=
    promote scope ((h.confined j).toRulesWithin.trans (t.other_within j)) (D.run x z) (inside x z)
  valid x z f hf := by
    obtain ⟨g,hr,_,_,hv⟩ := simulate scope
      ((h.confined j).toRulesWithin.trans (t.other_within j)) f (D.run x z) (inside x z)
    rw [hr]
    exact D.valid x z g (hv hf)
  priced x z f := by
    obtain ⟨g,_,hw,hc,_⟩ := simulate scope
      ((h.confined j).toRulesWithin.trans (t.other_within j)) f (D.run x z) (inside x z)
    rw [hw,hc]
    have hm := scope.measure.trans
      (((copySize.substitute t.domain).work_eval (sc := Scales.mk d)
        ((by decide : 2 ≤ 5).trans hd) _).trans (GI.Quartic.old_eval_le hd _ _))
    obtain ⟨workBound,callBound⟩ := D.priced x z g
    constructor
    · apply le_trans _ (h.topWork j)
      change _ ≤ (q.prices.work.substitute (copySize.substitute t.domain).asWork).eval _ _
      rw [Monomial.substitute_eval]
      exact workBound.trans (q.prices.work.mono_size _ hm)
    · apply le_trans _ (h.confined j).localCalls
      change _ ≤ (q.prices.calls.substitute (copySize.substitute t.domain)).eval _ _
      rw [Monomial.substitute_eval]
      exact callBound.trans (q.prices.calls.mono_size _ scope.measure)

def raisedTop (h : Bounds t e table q) (T : ConfinedEquations hd k q) (he : F.Exact)
    (scope : R.Raised F (copySize.substitute t.domain) t.depth) :
    Raised.TopService R F t.rules hd k (localWork t.other j) (localCalls t.other j) :=
  promoteTop h scope (T F he).val (T F he).property

end GI.Faithful.Ordinary.Frame.Quartic
