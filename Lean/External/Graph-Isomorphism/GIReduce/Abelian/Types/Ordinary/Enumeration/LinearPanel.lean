module

public import GIReduce.Abelian.Types.Ordinary.Enumeration.LinearReturns
public import GIReduce.Abelian.Preliminary.Enumeration.Match.Step

@[expose] public section

/-!
# The first matching panel on a principal chart

The available top and the row logarithms both come from the
original equation. The full ambient group of the current frame is
not required to have bounded order.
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

variable (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (L : Linear R t hd k)

def matchPanel : L.Panel X e := by
  intro b y hy h go hb
  let q := L.task
  let F := L.frame
  let u := L.equation.source.inside
  let a := L.equation.live
  let he := L.exact
  exact (L.presentation b).enumerationMatchingStep y (L.lifts b y) L.denote (L.gate b y) go
    (q.principal_direct_valid F u a he b hb) (q.principal_moves F)
    ((q.orbitProjection F).top_onto q.leaf.frame.action) (image_iso q.leaf.simple)
    (q.type_nontrivial F a) (q.principal_class F he) (q.orbitNumbered F he)
    S.order hd ha L.scope allotted price S.tables S.correct S.priced
    (F.degree_le.trans L.base.degree_le_measure) (q.principal_rows F)
    (q.type_log F u a) (q.top_size F he) (fun hg => hg.2.1)

def runStages : L.stages X e :=
  L.returns X S price (L.matchPanel X S price ha allotted)

theorem runStages_eq (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy)) (go : L.respond X (.preliminary b y hy) h)
    (hb : L.ProbeValid b) :
    L.runStages X S price ha allotted b y hy h go =
      L.validReturns X S price (L.matchPanel X S price ha allotted) b y hy h go hb :=
  L.returns_eq X S price _ b y hy h go hb

end Linear
end GI.Faithful.Ordinary.Frame.Enumeration
