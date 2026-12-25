module

public import GIReduce.Bound.Enumeration.Ordinary.Vector

@[expose] public section

/-!
# Mixed jobs and the two preliminary panels

Both panels return to the original family of ordinary and vector
addresses. Their work is bounded at the new scale while the packet
and call allowances keep the original short scale.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {hd : 5 ≤ d} (X : Tariff.Auxiliary.{1})

namespace Linear

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (L : Linear R t hd k)

abbrev stages (e : ℕ) :=
  ∀ (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h),
    (L.presentation b).pairedHandlers y (L.lifts b y) L.denote (L.gate b y) go
      (L.task.principalMass L.frame) (Enumeration.work t j) (Enumeration.calls t j)

def chart (H : L.stages X e) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h) :
    Branch.Action go (Enumeration.work t j) (Enumeration.calls t j) :=
  (L.presentation b).pairedStageAction y (L.lifts b y) L.denote (L.gate b y) go
    (L.task.principalMass L.frame) (Enumeration.work t j) (Enumeration.calls t j)
    (H b y hy h go)
    (L.task.principal_script_spec L.frame L.equation.source.inside L.equation.live L.exact b y)
    rfl rfl (fun a => a) (fun _ f hb hy => f ⟨hb,hy⟩)

def route (V : VectorService R t e (extended R t e hd k X))
    (H : ∀ L : Linear R t hd k, L.stages X e)
    (z : (LinearSolver.jobs R t e hd k).Job)
    (go : Mixed.Respond R t e (extended R t e hd k X) (.inr (.inl (.inl z)))) :
    Branch.Action go (Enumeration.work t j) (Enumeration.calls t j) := by
  obtain ⟨⟨u,F,he,scope,x,hx,w⟩,h⟩ := z
  let A : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
  cases w with
  | compare a s y => exact A.comparison X V a s y h go
  | probe a => exact A.probe X V a h go
  | preliminary b y hy => exact A.chart X (H A) b y hy h go

end Linear

namespace Orbit

export GI.Faithful.Ordinary.Frame.Quartic.Orbit (Job gate lifts spec cut)

variable (z : Job R t e hd k)

export GI.Faithful.Ordinary.Frame.Quartic.Orbit (respond)

abbrev stages :=
  ∀ go : respond X z,
    z.data.presentation.pairedHandlers z.data.request (lifts z) z.data.denote (gate z) go
      z.data.price (Enumeration.work t j) (Enumeration.calls t j)

def route (H : stages X z) (go : respond X z) :
    Branch.Action go (Enumeration.work t j) (Enumeration.calls t j) :=
  z.data.presentation.pairedStageAction z.data.request (lifts z) z.data.denote
    (gate z) go z.data.price (Enumeration.work t j) (Enumeration.calls t j) (H go)
    (spec z) rfl rfl (fun a => a) (fun _ h => h)

end Orbit

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {hd : 5 ≤ d} {X : Tariff.Auxiliary.{1}}

export GI.Faithful.Ordinary.Frame.Quartic (vectorInclusion extraInclusion)

abbrev AttachmentActions (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) :=
  ∀ z : X.Job, ∀ go : Mixed.Respond R t e (extended R t e hd k X) (.inr (.inr (.inr z))),
    Branch.Action go (work t j) (calls t j)

structure Inputs (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) where
  vector : VectorService R t e (extended R t e hd k X)
  principal : ∀ L : Linear R t hd k, L.stages X e
  orbit : ∀ z : Orbit.Job R t e hd k, Orbit.stages X z
  attachment : AttachmentActions R t e hd k X

namespace Inputs

variable (I : Inputs R t e hd k X)

def run : ∀ z (go : Mixed.Respond R t e (extended R t e hd k X) (.inr z)),
    Branch.Action go (work t j) (calls t j)
  | .inl (.inl z), go => Linear.route X I.vector I.principal z go
  | .inl (.inr z), go => Orbit.route X z (I.orbit z) go
  | .inr (.inl z), go =>
    @I.vector z.prime z.dim z.width z.top z.isPrime z.points z.finite z.dec
      z.frame z.problem z.bounded z.roots z.reached z.localMass _ go rfl rfl
      z.pair (fun a => a) (fun _ h => h)
  | .inr (.inr z), go => I.attachment z go

def addresses : Addresses R t e hd k where
  X := extended R t e hd k X
  linear := (Tariff.Auxiliary.inl _ _).trans (Tariff.Auxiliary.inl _ _)
  orbit := (Tariff.Auxiliary.inr _ _).trans (Tariff.Auxiliary.inl _ _)
  run := I.run

def active (X : ∀ {j : Internal d}, Frame j → Tariff.Auxiliary.{1})
    (H : ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass →
      Inputs R t e hd k (X R)) : Active t e hd k where
  atRoot R he hm := (H R he hm).addresses

end Inputs

end GI.Faithful.Ordinary.Frame.Enumeration
