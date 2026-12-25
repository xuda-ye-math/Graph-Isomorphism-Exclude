module

public import GIReduce.Abelian.Types.Ordinary.Active
public import GIReduce.Bound.Height.Late.Residual
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Schedule

@[expose] public section

/-!
# Shared prices for a reached ordinary node

The two possible presentations of an equation use the same domain
allowance. Each of the two linear cases, the paired comparison and the
top calculation receives its own price within a single local reserve.
Setting the mixed path exponent first avoids a circular size estimate.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Faithful.Ordinary.Elementary

variable {d e : ℕ} {t : Raised.Plan} {table top : Rules}

/-- Provisions for the equations confined to the current top. -/
def topRate (t : Raised.Plan) (q : Rules) :=
  Raised.TopService.budget q (copySize.substitute t.domain) t.depth

/-- The rates are fixed independently of the root and its presentation. -/
structure Coverage (t : Raised.Plan) (e : ℕ) (table top : Rules) : Prop where
  paths : Mixed.Budget t e
  sparse : sparseExponent t.a 0 + 2 ≤ e
  linear : ∀ {d : ℕ} (j : Internal d), LinearSolver.Grant t j
  orbit : ∀ {d : ℕ} (j : Internal d), OrbitSolver.Grant t j
  late : ∀ {d : ℕ} (j : Internal d), Raised.Late.Available t table j
  confined : ∀ {d : ℕ} (j : Internal d), Raised.Late.Fits j (topRate t top) t.other

namespace Coverage

/-- Later extensions, for example the local work of auxiliary tasks,
cannot invalidate any of the original four prices. -/
theorem extend (h : Coverage t e table top) (extra : Rules) :
    Coverage {t with other := t.other.pool extra} e table top where
  paths := h.paths.other _
  sparse := h.sparse
  linear j := (h.linear j).enlarge extra
  orbit j := (h.orbit j).enlarge extra
  late j := (h.late j).trans (Raised.Late.Fits.left j t.other extra)
  confined j := (h.confined j).trans (Raised.Late.Fits.left j t.other extra)

variable (t : Raised.Plan) (table top : Rules)

def width := sparseExponent t.a 0 + 2

noncomputable def prepare := Mixed.prepare t (width t)

noncomputable def activeRate := (LinearSolver.rate t).pool (OrbitSolver.rate t)

noncomputable def localRate := (activeRate t).pool ((Raised.Late.tariff t table).pool (topRate t top))

noncomputable def install : Raised.Plan := { t with other := t.other.pool (localRate t table top) }

/-- Keep the original allowance so independently priced child
algorithms can still submit their old requests. -/
theorem retained (j : Internal d) : Raised.Late.Fits j t.other (install t table top).other :=
  Raised.Late.Fits.left j _ _

theorem active_le (j : Internal d) :
    Raised.Late.Fits j (activeRate t) (install t table top).other :=
  (Raised.Late.Fits.left j _ _).trans (Raised.Late.Fits.right j _ _)

theorem pair_le (j : Internal d) :
    Raised.Late.Fits j ((Raised.Late.tariff t table).pool (topRate t top)) (install t table top).other :=
  (Raised.Late.Fits.right j _ _).trans (Raised.Late.Fits.right j _ _)

theorem installed (p : Mixed.Budget t e) (s : sparseExponent t.a 0 + 2 ≤ e) :
    Coverage (install t table top) e table top where
  paths := p.other _
  sparse := s
  linear j :=
    let h := (Raised.Late.Fits.left j (LinearSolver.rate t) (OrbitSolver.rate t)).trans
      (active_le t table top j)
    ⟨h.toRulesWithin,h.localWork,h.localCalls⟩
  orbit j :=
    let h := (Raised.Late.Fits.right j (LinearSolver.rate t) (OrbitSolver.rate t)).trans
      (active_le t table top j)
    ⟨h.toRulesWithin,h.localWork,h.localCalls⟩
  late j :=
    (Raised.Late.Fits.left j (Raised.Late.tariff t table) (topRate t top)).trans (pair_le t table top j)
  confined j :=
    (Raised.Late.Fits.right j (Raised.Late.tariff t table) (topRate t top)).trans (pair_le t table top j)

/-- A single choice of rates covers the two presentations of every
ordinary task, with no lower bound on an input price exponent. -/
noncomputable def plan := install (prepare t) table top

theorem covered : Coverage (plan t table top) (width t) table top :=
  installed (prepare t) table top (Mixed.prepared t (Nat.le_add_right _ 2)) le_rfl

end Coverage

end GI.Faithful.Ordinary.Frame.Quartic
