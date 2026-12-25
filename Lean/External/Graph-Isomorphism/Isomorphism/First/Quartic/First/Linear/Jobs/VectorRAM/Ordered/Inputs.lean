module

public import GIReduce.Bound.Enumeration.Ordinary.Installed
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Inheritance
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Inputs

@[expose] public section

/-!
# Point order and source preservation at each auxiliary address

Comparisons and probes retain the points of their linear question,
while a recursive vector port already has its own induction hypothesis.
All other addresses return only to ordinary tickets.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Faithful.Ordinary.Frame.Enumeration.Prepared

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} {hd : 5 ≤ d}

open GI.Tables GI.Vector.Homogeneous.Terminal

def KeepsOrder (I : Inputs R t e hd k (fullAttachments R t e)) : Prop :=
  ∀ z go (f : R.ShortAnswers t.rules), Honest go f → orderedJob R t e hd k z →
    Mixed.Meets (family R t e hd k) (.inr z) (orderedJob R t e hd k) ((I.run z go).visits f)

variable (S : Core t hd k) (price : Mixed.Budget t e) (grant : Reserve.Grants t find q j)
    (search : Search R t e find) (terminal : Terminal R t e) (L : Linear R t hd k)

set_option maxHeartbeats 500000 in
theorem comparison_order (i : L.Label) (x y : L.Vector i)
    (h : L.reached (e := e) (.compare i x y))
    (go : L.respond (fullAttachments R t e) (.compare i x y) h) (f : R.ShortAnswers t.rules)
    (honest : Honest go f) (ordered : L.task.leaf.frame.points.Nodup) :
    Mixed.Meets (family R t e hd k) (L.address (fullAttachments R t e) (.compare i x y) h)
      (orderedJob R t e hd k)
      ((L.comparison _ (homogeneous S price grant search terminal) i x y h go).visits f) := by
  unfold Linear.comparison
  apply transport_order
  · exact honest
  · exact ordered
  exact L.task.comparison_sourced L.frame i L.scope.measure

set_option maxHeartbeats 500000 in
theorem probe_order (i : L.Label) (h : L.reached (e := e) (.probe i))
    (go : L.respond (fullAttachments R t e) (.probe i) h) (f : R.ShortAnswers t.rules)
    (honest : Honest go f) (ordered : L.task.leaf.frame.points.Nodup) :
    Mixed.Meets (family R t e hd k) (L.address (fullAttachments R t e) (.probe i) h)
      (orderedJob R t e hd k)
      ((L.probe _ (homogeneous S price grant search terminal) i h go).visits f) := by
  unfold Linear.probe
  apply transport_order
  · exact honest
  · exact ordered
  exact L.task.probe_sourced L.frame i L.scope.measure

variable (h : Bounds t e (lateTable t) (Top.rules t.rates)) (ha : 126 ≤ t.a)

set_option maxHeartbeats 800000 in
theorem inputs_order :
    KeepsOrder (inputs S h ha grant
      ⟨search,terminal,FullAttachment.actions R S h ha FullAttachment.copies_at_root⟩) := by
  intro z go f honest ordered
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|a)|(a|a)
  · let L : Linear R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s y =>
      exact comparison_order S h.paths grant search terminal L i s y path go f honest ordered
    | probe i => exact probe_order S h.paths grant search terminal L i path go f honest ordered
    | preliminary b y hy =>
      exact (L.chart_clear _ S h.paths b y hy path go ha (h.late j) f).meets _
  · exact (Orbit.route_clear _ S h.paths ha (h.late j) a go f).meets _
  · exact @homogeneous_order d e k j R t find q hd S h.paths grant search terminal
      a.prime a.dim a.width a.top a.isPrime a.points a.finite a.dec a.frame a.problem
      a.bounded a.roots a.reached a.localMass _ go rfl rfl a.pair (fun a => a) (fun _ h => h)
      f honest ordered.1 ordered.2
  exact (FullAttachment.actions_clear R S h ha FullAttachment.copies_at_root a go f).meets _

variable {r r₀ : Rates} {w₀ c₀ : Monomial}

theorem withTables_order
    (g : Reserve.Grants t Relative.corePrice (Threshold.rate t r r₀ w₀ c₀) j)
    (get : Terminal.Enumeration.MatchProvider r d) (price : AffineSolve.Enumeration.Uniform d r r₀ w₀ c₀) :
    KeepsOrder (inputs (R := R) S h ha g (withTables S h ha g get price)) := by
  apply inputs_order

end GI.Faithful.Ordinary.Frame.Enumeration.Prepared
