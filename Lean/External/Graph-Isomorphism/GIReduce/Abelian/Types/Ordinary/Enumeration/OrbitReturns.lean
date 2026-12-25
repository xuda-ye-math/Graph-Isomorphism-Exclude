module

public import GIReduce.Abelian.Types.Ordinary.Enumeration.Return
public import GIReduce.Abelian.Types.Ordinary.Quartic.Rows
public import GIReduce.Abelian.Preliminary.Enumeration.Match.Step

@[expose] public section

/-!
# The complete orbit preliminary action

The orbit presentation is valid independently of earlier answers.
Only the normalization and final correctness depend on the gate.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (X : Tariff.Auxiliary.{1}) (S : Core t hd k) (price : Mixed.Budget t e)

namespace Orbit

variable (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (z : Job R t e hd k)

set_option maxHeartbeats 1150000 in
def runStages : stages X z := by
  intro go
  let y := z.data
  let q := y.task
  let F := y.frame
  let u := y.equation.source.inside
  let a := y.equation.live
  let b := y.live
  let w := y.seed
  let he := y.exact
  let h := q.orbit_cut F w b
  let data := q.orbit_geometry F w b a
  let first := y.presentation.enumerationMatchingStep y.request (lifts z) y.denote (gate z) go
    h.toValid (q.orbit_moves F w b) (q.orbitStructure F w b).top_onto
    (q.orbit_uniform F w b) data.rows (q.orbitStructure_class F w b he)
    (q.orbitNumbered F he) S.order hd ha y.scope allotted price S.tables S.correct S.priced
    (F.degree_le.trans y.base.degree_le_measure) (q.orbit_rows F w b)
    (fun i => q.orbit_log F w b a i u) (q.top_size F he) (fun hg => hg)
  exact h.enumerationWithMatching y.input.gens y.input.generated (q.orbitStructure_class F w b he)
    (q.orbitLayout F w) data (q.orbit_bounded F w)
    (q.orbit_moves F w b) (q.orbit_uniform F w b) S.models S.estimates
    (q.orbit_admissible F w b a) (q.orbitMass_pos F w b a) go price hd z.reached rfl
    y.request (lifts z) (gate := gate z) (fun _ => q.orbit_full F w b y.request) first

end Orbit
end GI.Faithful.Ordinary.Frame.Enumeration
