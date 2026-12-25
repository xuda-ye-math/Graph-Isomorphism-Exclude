module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Posted
public import GIReduce.Abelian.Types.Ordinary.Enumeration.OrbitReturns

@[expose] public section

/-!
# The orbit chart as an actual mixed site

The chart order, width and all matching credentials are those of the
orbit presentation. Its semantic validity does not depend on previous
answers.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Bound GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Host

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (S : Core t hd k) (price : Mixed.Budget t e)
    (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    (good : ∀ q : R.Request t.rules, q.val.Good (f q))
    (z : Orbit.Job R t e hd k)

set_option maxHeartbeats 1150000 in
def orbitStage : Matching.Stage := by
  let y := z.data
  let q := y.task
  let F := y.frame
  let w := y.seed
  exact {
    x := orbitSetting z
    t := t
    e := e
    j := j
    l := y.base
    R := R
    F := F
    ord := S.order
    hd := hd
    ha := ha
    scope := y.scope
    allotted := allotted
    price := price
    T := S.tables
    correct := S.correct
    priced := S.priced
    size := F.degree_le.trans y.base.degree_le_measure
    rows := q.orbit_rows F w y.live
    width := fun i => q.orbit_log F w y.live y.equation.live i y.equation.source.inside
    top := q.top_size F y.exact
    f := f
    header := false :: Codec.nat.put j.measure }

abbrev orbitNode : (extraJobs R t e hd k).Job := .inl (.inr z)

set_option maxHeartbeats 1150000 in
def orbitSite : Site := by
  let y := z.data
  let q := y.task
  let F := y.frame
  let w := y.seed
  exact {
    a := orbitStage S price ha allotted f z
    mask := q.orbit_masked F w
    size := rfl
    header := rfl
    good := good
    w := q.orbitDegree F w
    hw := q.orbit_bounded F w
    models := S.models
    est := S.estimates
    v := q.orbitWeight F w
    adm := q.orbit_admissible F w y.live y.equation.live
    pos := q.orbitMass_pos F w y.live y.equation.live
    X := extraJobs R t e hd k
    A := auxWire R t e hd k
    P := P
    node := .inr (orbitNode z)
    reach := z.reached
    hl := rfl
    gate := Orbit.gate z
    full := fun _ => q.orbit_full F w y.live y.request
    normalized := fun hg => hg }

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
