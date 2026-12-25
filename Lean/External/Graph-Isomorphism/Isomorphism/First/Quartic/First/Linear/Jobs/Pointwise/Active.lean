module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Controller
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Charts
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Inputs

@[expose] public section

/-!
# Every ordinary child of either active preliminary chart is masked

The proof is valid for arbitrary saved probes. An invalid history
gives the empty visit list. On a valid history the prepared principal
chart supplies the required mask. The orbit chart uses its own mask.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (X : Tariff.Auxiliary.{1}) (S : Core t hd k) (price : Mixed.Budget t e)

namespace Linear

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (L : Linear R t hd k)

variable (panel : L.Panel X e) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h)


open GI.Abelian.Preliminary.Cover.Chart

set_option maxHeartbeats 650000 in
theorem validReturns_clear (hb : L.ProbeValid b) (f : R.ShortAnswers t.rules) :
    Preserves (L.validReturns X S price panel b y hy h go hb) f := by
  let q := L.task
  let F := L.frame
  let hu := L.equation.source.inside
  let ha := L.equation.live
  let he := L.exact
  have pos : 1 ≤ total (q.typeWeight F) :=
    (q.principal_pos F).trans_eq (q.total_mass F).symm
  exact GI.Abelian.Preliminary.Cover.Chart.rewriteMass_clear
    (q.total_mass F) _ f ((q.principal_cut F hu ha he b hb).withMatching_clear
      (q.principalGenerators F hu ha) (q.principal_generated F hu ha)
      (q.principal_class F he) (q.principalLayout F hu ha he b)
      (q.principal_geometry F hu ha he b hb) (q.principal_bounded F hu ha he b)
      (q.principal_moves F) (image_iso q.leaf.simple) S.models S.estimates
      (q.type_admissible F) pos go price hd h rfl y (L.lifts b y)
      (gate := L.gate b y) (fun hg => hg.2.2) (panel b y hy h go hb)
      f (q.principal_masked F hu ha he b))

set_option maxHeartbeats 450000 in
theorem returns_clear (f : R.ShortAnswers t.rules) :
    Preserves (L.returns X S price panel b y hy h go) f := by
  unfold returns
  apply GI.Abelian.Preliminary.Cover.Chart.onHistory_clear
  exact fun hb => L.validReturns_clear X S price panel b y hy h go hb f

variable (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)

theorem chart_clear (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (extended R t e hd k X) (L.address X (.preliminary b y hy) h)
      ((L.chart X (L.runStages X S price ha allotted) b y hy h go).visits f) := by
  unfold chart
  apply GI.Abelian.Preliminary.Cover.Chart.pairedStageAction_clear
  exact L.returns_clear X S price (L.matchPanel X S price ha allotted) b y hy h go f

end Linear

namespace Orbit

variable (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (z : Job R t e hd k)

set_option maxHeartbeats 500000 in
theorem route_clear (go : respond X z) (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (extended R t e hd k X) (.inr (.inl (.inr z)))
      ((route X z (runStages X S price ha allotted z) go).visits f) := by
  unfold route
  apply GI.Abelian.Preliminary.Cover.Chart.pairedStageAction_clear
  intro s
  unfold runStages
  apply GI.Abelian.Preliminary.Cover.Chart.Cut.withMatching_clear
  exact z.data.task.orbit_masked z.data.frame z.data.seed

end Orbit

end GI.Faithful.Ordinary.Frame.Enumeration
