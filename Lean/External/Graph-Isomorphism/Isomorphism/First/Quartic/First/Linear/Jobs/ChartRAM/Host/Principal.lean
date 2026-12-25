module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Posted
public import GIReduce.Abelian.Types.Ordinary.Enumeration.LinearPanel

@[expose] public section

/-!
# A principal chart following a valid probe

The proof of validity is supplied by reachability at the installed
invocation. It fixes the mathematical chart but is never tested by
the local implementation.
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
    (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (path : L.reached (e := e) (.preliminary b y hy))
    (hb : L.ProbeValid b)

set_option maxHeartbeats 1150000 in
def principalStage : Matching.Stage := by
  let q := L.task
  let F := L.frame
  exact {
    x := principalSetting L b y hb
    t := t
    e := e
    j := j
    l := L.base
    R := R
    F := F
    ord := S.order
    hd := hd
    ha := ha
    scope := L.scope
    allotted := allotted
    price := price
    T := S.tables
    correct := S.correct
    priced := S.priced
    size := F.degree_le.trans L.base.degree_le_measure
    rows := q.principal_rows F
    width := q.type_log F L.equation.source.inside L.equation.live
    top := q.top_size F L.exact
    f := f
    header := false :: Codec.nat.put j.measure }

abbrev principalNode := atFirst L (.preliminary b y hy) path

set_option maxHeartbeats 1150000 in
def principalSite : Site := by
  let q := L.task
  let F := L.frame
  let u := L.equation.source.inside
  let a := L.equation.live
  exact {
    a := principalStage S price ha allotted f L b y hb
    mask := q.principal_masked F u a L.exact b
    size := rfl
    header := rfl
    good := good
    w := q.multiplicity F a (q.baseType F) * F.slotWidth
    hw := q.principal_bounded F u a L.exact b
    models := S.models
    est := S.estimates
    v := q.typeWeight F
    adm := q.type_admissible F
    pos := (q.principal_pos F).trans_eq (q.total_mass F).symm
    X := extraJobs R t e hd k
    A := auxWire R t e hd k
    P := P
    node := .inr (principalNode L b y hy path)
    reach := path
    hl := rfl
    gate := L.gate b y
    full := fun hg => hg.2.2
    normalized := fun hg => hg.2.1 }

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
