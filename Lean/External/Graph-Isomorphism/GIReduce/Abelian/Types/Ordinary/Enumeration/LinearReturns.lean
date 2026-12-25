module

public import GIReduce.Abelian.Types.Ordinary.Enumeration.Return
public import GIReduce.Abelian.Types.Ordinary.Quartic.Rows
public import GIReduce.Abelian.Types.Ordinary.Quartic.Replay

@[expose] public section

/-!
# Both ordinary returns on a stamped principal chart

The probe is guaranteed at every honest prefix. The branch that
extends the algorithm outside such prefixes makes no requests.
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

abbrev ProbeValid (b : L.Saved) :=
  L.task.ProbeGood L.frame L.equation.source.inside L.equation.live b

abbrev Panel (e : ℕ) :=
  ∀ (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h),
    L.ProbeValid b → (L.presentation b).FirstStep L.denote (L.gate b y) go
      (Enumeration.work t j) (Enumeration.calls t j) ((L.presentation b).firstTest y (L.lifts b y))

variable (panel : L.Panel X e) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h)

def validReturns (hb : L.ProbeValid b) :
    (L.presentation b).pairedHandlers y (L.lifts b y) L.denote (L.gate b y) go
      (L.task.principalMass L.frame) (Enumeration.work t j) (Enumeration.calls t j) := by
  let q := L.task
  let F := L.frame
  let hu := L.equation.source.inside
  let ha := L.equation.live
  let he := L.exact
  have pos : 1 ≤ total (q.typeWeight F) :=
    (q.principal_pos F).trans_eq (q.total_mass F).symm
  rw [← L.task.total_mass L.frame]
  exact (q.principal_cut F hu ha he b hb).enumerationWithMatching
    (q.principalGenerators F hu ha) (q.principal_generated F hu ha)
    (q.principal_class F he) (q.principalLayout F hu ha he b)
    (q.principal_geometry F hu ha he b hb) (q.principal_bounded F hu ha he b)
    (q.principal_moves F) (image_iso q.leaf.simple) S.models S.estimates
    (q.type_admissible F) pos go price hd h rfl y (L.lifts b y)
    (gate := L.gate b y) (fun hg => hg.2.2) (panel b y hy h go hb)

def returns : L.stages X e :=
  fun b y hy h go => GI.Abelian.Preliminary.Cover.Chart.onHistory
    (fun hg : L.gate b y => hg.1)
    (L.validReturns X S price panel b y hy h go)

theorem returns_eq (hb : L.ProbeValid b) :
    L.returns X S price panel b y hy h go = L.validReturns X S price panel b y hy h go hb :=
  GI.Abelian.Preliminary.Cover.Chart.onHistory_eq _ _ hb

end Linear
end GI.Faithful.Ordinary.Frame.Enumeration
