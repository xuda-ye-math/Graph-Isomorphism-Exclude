module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Entries
public import GIReduce.Abelian.Types.Ordinary.Quartic.Preliminary
public import GIReduce.Abelian.Types.Ordinary.Quartic.Orbit
public import GIReduce.Abelian.Preliminary.Quartic.Allowance.Chart

@[expose] public section

/-!
# Active equations in a family closed under vector descent

The principal and orbit scripts keep their original hypotheses and
mixed labels. Their preliminary stages can return to ordinary frames
while the two vector entries can also issue recursive relative jobs.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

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
      (L.task.principalMass L.frame) (Quartic.work t j) (Quartic.calls t j)

def chart (H : L.stages X e) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.respond X (.preliminary b y hy) h) :
    Branch.Action go (Quartic.work t j) (Quartic.calls t j) :=
  (L.presentation b).pairedStageAction y (L.lifts b y) L.denote (L.gate b y) go
    (L.task.principalMass L.frame) (Quartic.work t j) (Quartic.calls t j)
    (H b y hy h go)
    (L.task.principal_script_spec L.frame L.equation.source.inside L.equation.live L.exact b y)
    rfl rfl (fun a => a) (fun _ f hb hy => f ⟨hb,hy⟩)

def route (V : VectorService R t e (extended R t e hd k X))
    (H : ∀ L : Linear R t hd k, L.stages X e)
    (z : (LinearSolver.jobs R t e hd k).Job)
    (go : Mixed.Respond R t e (extended R t e hd k X) (.inr (.inl (.inl z)))) :
    Branch.Action go (Quartic.work t j) (Quartic.calls t j) := by
  obtain ⟨⟨u,F,he,scope,x,hx,w⟩,h⟩ := z
  let A : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
  cases w with
  | compare a s y => exact A.comparison X V a s y h go
  | probe a => exact A.probe X V a h go
  | preliminary b y hy => exact A.chart X (H A) b y hy h go

end Linear

namespace Orbit

variable (z : Job R t e hd k)

abbrev respond := Mixed.Respond R t e (extended R t e hd k X) (.inr (.inl (.inr z)))

abbrev stages :=
  ∀ go : respond X z,
    z.data.presentation.pairedHandlers z.data.request (lifts z) z.data.denote (gate z) go
      z.data.price (Quartic.work t j) (Quartic.calls t j)

def route (H : stages X z) (go : respond X z) :
    Branch.Action go (Quartic.work t j) (Quartic.calls t j) :=
  z.data.presentation.pairedStageAction z.data.request (lifts z) z.data.denote
    (gate z) go z.data.price (Quartic.work t j) (Quartic.calls t j) (H go)
    (spec z) rfl rfl (fun a => a) (fun _ h => h)

end Orbit

end GI.Faithful.Ordinary.Frame.Quartic
