module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Linear

@[expose] public section

/-!
# The principal preliminary action at a reached address

Each script is run on the original elementary chart, with the saved
probe supplying the invisible list. Normalization remains a premise
only of the semantic implication in the stamped request.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
  {hd : 5 ≤ d}

namespace Linear

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (L : Linear R t hd k)

abbrev presentation (b : L.Saved) :=
  L.task.principalDirect L.frame L.equation.source.inside L.equation.live L.exact b

abbrev lifts (b : L.Saved) (y : L.Chart) :=
  L.task.principalLifts L.frame L.equation.source.inside L.equation.live L.exact b y

abbrev denote := L.task.principalInterpret L.frame L.equation.source.inside L.equation.live

abbrev gate (b : L.Saved) (y : L.Chart) :=
  L.task.principalGate L.frame L.equation.source.inside L.equation.live b y

abbrev Handlers (e : ℕ) :=
  ∀ (b : L.Saved) (y : L.Chart) (hy : L.fits y)
    (h : L.reached (e := e) (.preliminary b y hy))
    (go : L.Response (.preliminary b y hy) h),
    (L.presentation b).handlers y (L.lifts b y) L.denote (L.gate b y) go
      (L.task.principalMass L.frame) (Quartic.work t j) (Quartic.calls t j)

def preliminary (H : L.Handlers e) : L.Preliminary e :=
  fun b y hy h go =>
    (L.presentation b).stageAction y (L.lifts b y) L.denote (L.gate b y) go
      (L.task.principalMass L.frame) (Quartic.work t j) (Quartic.calls t j)
      (H b y hy h go)
      (L.task.principal_script_spec L.frame L.equation.source.inside L.equation.live L.exact b y)
      rfl rfl (fun a => a) (fun _ f hb hy => f ⟨hb,hy⟩)

end Linear

end GI.Faithful.Ordinary.Frame.Quartic
