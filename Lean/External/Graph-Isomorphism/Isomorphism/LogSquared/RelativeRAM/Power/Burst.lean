module

public import Isomorphism.LogSquared.RelativeRAM.Power.Forget

@[expose] public section

/-! # The square of all ordered tag pairs at one height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

structure Burst extends Level where
  E : ℕ
  W : ℕ
  S : ∀ a, Star.Site (p.children a).action (Wide.width x.X.d x.X.w) E W
  k : ℕ
  β : RightAction x.H (Fin k)
  r : Layer σ β

namespace Burst
variable (v : Burst)
abbrev tag (a : v.row) : Tag := ⟨v.toLevel,a,v.E,v.W,v.S a⟩
abbrev query (a b : Fin v.m) : Star.Solver (Relay.Q v.x) (Answer v.x.H) := (v.tag a).arrow b
abbrev program (a b : Fin v.m) := Gate.send v.x.h.cap (v.query a b)

abbrev queries := Star.matrix (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
abbrev matrix := Gate.send v.x.h.cap v.queries
abbrev rows := v.x.X.output v.matrix

theorem cell (a b : Fin v.m) : v.rows a b = v.x.X.output (v.program a b) := by
  unfold rows matrix program Sweep.Port.output
  erw [Gate.run,Gate.run]
  exact Star.matrix_apply (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query _ a b

theorem trace : v.x.X.log v.matrix =
    (Tables.Layer.pairs v.m).flatMap (fun j => v.x.X.log (v.program j.1 j.2)) := by
  unfold matrix program Sweep.Port.log Gate.send
  unfold events queries
  erw [Query.requests_substitute,Star.matrix_requests
    (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
    (Gate.replies v.x.h.cap v.x.X.f),List.flatMap_assoc,List.flatMap_assoc]
  apply congrArg (List.flatMap · (Tables.Layer.pairs v.m))
  funext j
  erw [Query.requests_substitute,List.flatMap_assoc]
  rfl

abbrev word := Focus.grid v.x.D.base v.rows

abbrev next : Level := ⟨v.x,v.m,v.k,v.σ,v.β,v.r,v.rows,Row.parent_fixed v.p v.fixed⟩
abbrev results := v.queries.bind (fun z => .done (Star.forget v.x.D.base v.r z))
abbrev send := Relay.send v.x v.results
abbrev output := v.x.X.output v.send

theorem log : v.x.X.log v.send = v.x.X.log v.matrix := by
  unfold send results
  rw [Relay.log]
  exact List.append_nil _

theorem result : v.output = v.next.forget := by
  unfold output send results
  rw [Relay.output]
  rfl

end Burst

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
