module

public import GIReduce.Bound.Enumeration.Ordinary.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Inputs
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Vector

@[expose] public section

/-!
# Every attachment emitted by a prepared input is eligible

The vector cases need correctness of the child replies. In each
chart case all visits are ordinary, hence the condition on private
attachment addresses holds vacuously.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]
namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {hd : 5 ≤ d} {q : Rules}

theorem _root_.GI.Faithful.Ordinary.Frame.Mixed.OrdinaryOnly.meets
    {X : Tariff.Auxiliary.{1}} {z : Mixed.Ticket R e ⊕ X.Job}
    {l : List ((Mixed.family R e X).Child z)} (h : Mixed.OrdinaryOnly X z l)
    (ok : X.Job → Prop) : Mixed.Meets X z ok l :=
  Mixed.Meets.mono (ok := fun _ => False) h (fun _ a => a.elim)

def Inputs.Gated (I : Inputs R t e hd k (fullAttachments R t e)) : Prop :=
  ∀ z go (f : R.ShortAnswers t.rules), Prepared.Honest go f →
    Mixed.Meets (Prepared.family R t e hd k) (.inr z) (Prepared.admissibleJob R t e hd k) ((I.run z go).visits f)

namespace Prepared

variable (S : Core t hd k) (h : Bounds t e (lateTable t) (Top.rules t.rates))
    (ha : 126 ≤ t.a) (grant : Reserve.Grants t find q j)

set_option maxHeartbeats 800000 in
theorem inputs_gated (search : Search R t e find) (terminal : Terminal R t e) :
    (inputs S h ha grant
      ⟨search,terminal,FullAttachment.actions R S h ha FullAttachment.copies_at_root⟩).Gated := by
  intro z go f honest
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|a)|(a|a)
  · let L : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare a s y =>
      exact comparison_meets S h.paths grant search terminal L a s y path go f honest
    | probe a =>
      exact probe_meets S h.paths grant search terminal L a path go f honest
    | preliminary b y hy =>
      exact (L.chart_clear _ S h.paths b y hy path go ha (h.late j) f).meets _
  · exact (Orbit.route_clear _ S h.paths ha (h.late j) a go f).meets _
  · exact @homogeneous_meets d e k j R t find q hd S h.paths grant search terminal
      a.prime a.dim a.width a.top a.isPrime a.points a.finite a.dec a.frame a.problem
      a.bounded a.roots a.reached a.localMass _ go rfl rfl a.pair (fun a => a) (fun _ h => h) f honest
  · exact (FullAttachment.actions_clear R S h ha FullAttachment.copies_at_root a go f).meets _

variable {r r₀ : Rates} {w₀ c₀ : Monomial}

theorem withTables_gated
    (g : Reserve.Grants t Relative.corePrice (Threshold.rate t r r₀ w₀ c₀) j)
    (get : Terminal.Enumeration.MatchProvider r d) (price : AffineSolve.Enumeration.Uniform d r r₀ w₀ c₀) :
    (inputs (R := R) S h ha g (withTables S h ha g get price)).Gated :=
  inputs_gated S h ha g (algorithm hd) (Threshold.fromTables S h.paths g get price)

end Prepared

end GI.Faithful.Ordinary.Frame.Enumeration
