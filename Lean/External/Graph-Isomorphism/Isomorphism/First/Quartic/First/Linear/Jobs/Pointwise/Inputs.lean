module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Vector
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Active
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Action
public import GIReduce.Bound.Enumeration.Ordinary.Complete

@[expose] public section

/-!
# The prepared six auxiliary actions generate only admissible tickets

A single structural check handles every short-answer oracle and every
callback. It is independent of which threshold solver is supplied,
provided that its terminal answer is a short program. Thus the
installation only has to expose its actual attachment procedure.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {hd : 5 ≤ d} {q : Rules}

def Inputs.Clear (I : Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)) : Prop :=
  ∀ z go (f : R.ShortAnswers t.rules),
    Mixed.Clear (Prepared.family R t e hd k) (.inr z) ((I.run z go).visits f)

namespace Prepared

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

variable (S : Core t hd k) (h : Bounds t e (lateTable t) (Top.rules t.rates))
    (ha : 126 ≤ t.a) (grant : Reserve.Grants t find q j)

set_option maxHeartbeats 800000 in
theorem inputs_clear (search : Search R t e find) (terminal : Terminal R t e) :
    (inputs S h ha grant
      ⟨search,terminal,GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.actions R S h ha GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root⟩).Clear := by
  intro z go f
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|a)|(a|a)
  · let L : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare a s y =>
      exact comparison_clear S h.paths grant search terminal L a s y path go f
    | probe a =>
      exact probe_clear S h.paths grant search terminal L a path go f
    | preliminary b y hy =>
      exact (L.chart_clear _ S h.paths b y hy path go ha (h.late j) f).clear
  · exact (Orbit.route_clear _ S h.paths ha (h.late j) a go f).clear
  · exact @homogeneous_clear d e k j R t find q hd S h.paths grant search terminal
      a.prime a.dim a.width a.top a.isPrime a.points a.finite a.dec a.frame a.problem
      a.bounded a.roots a.reached a.localMass _ go rfl rfl a.pair (fun a => a) (fun _ h => h) f
  · exact (GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.actions_clear R S h ha GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root a go f).clear

variable {r r₀ : Rates} {w₀ c₀ : Monomial}

theorem withTables_clear
    (g : Reserve.Grants t Relative.corePrice (Threshold.rate t r r₀ w₀ c₀) j)
    (get : Terminal.Enumeration.MatchProvider r d) (price : AffineSolve.Enumeration.Uniform d r r₀ w₀ c₀) :
    (inputs (R := R) S h ha g (withTables S h ha g get price)).Clear :=
  inputs_clear S h ha g (algorithm hd) (Threshold.fromTables S h.paths g get price)

end Prepared

end GI.Faithful.Ordinary.Frame.Enumeration
