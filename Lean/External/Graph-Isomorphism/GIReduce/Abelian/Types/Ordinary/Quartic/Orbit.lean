module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Cut

@[expose] public section

/-!
# An orbit chart at its mixed address

The denotation and its center are computed from the chart before any
stage runs. The normalization premise occurs only in the answer contract.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Abelian.Preliminary GI.Faithful.Ordinary.OrbitSolver

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
  {hd : 5 ≤ d}

namespace Orbit

abbrev Job (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  Tracked R (domain t) t.depth e hd k

variable (z : Job R t e hd k)

abbrev goType := Mixed.Respond R t e (Quartic.jobs R t e hd k) (.inr (.inr z))

abbrev gate := z.data.task.OrbitDirect z.data.frame z.data.seed z.data.live z.data.request

abbrev lifts := z.data.task.orbitLifts z.data.frame z.data.seed z.data.request

abbrev Handlers (go : goType z) :=
  z.data.presentation.handlers z.data.request (lifts z) z.data.denote (gate z) go
    z.data.price (Quartic.work t j) (Quartic.calls t j)

set_option maxHeartbeats 800000 in
theorem spec (h : gate z) :
    Spec z.data.request z.data.denote (z.data.presentation.denotedCenter z.data.denote)
      (z.data.presentation.transcript z.data.request (lifts z)) :=
  z.data.task.orbitScript_spec z.data.frame z.data.seed z.data.live z.data.request h

theorem cut :
    let D := z.data.task.orbitStructure z.data.frame z.data.seed z.data.live
    z.data.presentation.Cut z.data.denote D.top D.product z.data.presentation.relations :=
  (z.data.task.orbitPresentation_valid z.data.frame z.data.seed z.data.live).cut
    (K := z.data.task.OrbitFamily z.data.frame z.data.seed)
    (z.data.task.orbit_moves z.data.frame z.data.seed z.data.live)
    (z.data.task.orbit_uniform z.data.frame z.data.seed z.data.live)

def action (H : ∀ go, Handlers z go) : OrbitAction (t := t) z :=
  fun go => z.data.presentation.stageAction z.data.request (lifts z) z.data.denote
    (gate z) go z.data.price (Quartic.work t j) (Quartic.calls t j) (H go)
    (spec z) rfl rfl (fun a => a) (fun _ h => h)

end Orbit

end GI.Faithful.Ordinary.Frame.Quartic
