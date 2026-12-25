module

public import Isomorphism.LogSquared.RelativeRAM.Power.Tower

@[expose] public section

/-! # Transmitting consecutive queries and advancing the table register -/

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
namespace Relay
variable (x : Fiber) {A B : Type}
abbrev Q := Wide.channel x.X.F x.X.c x.X.w (2*x.X.N)

variable (q : Star.Solver (Q x) A) (k : A → Star.Solver (Q x) B)

abbrev send := Gate.send x.h.cap q

theorem run : x.X.output (send x q) = q.run (Gate.replies x.h.cap x.X.f) :=
  Gate.run _ _ _

theorem output : x.X.output (send x (q.bind k)) =
    x.X.output (send x (k (x.X.output (send x q)))) := by
  erw [run,run,run,Query.run_bind]

theorem log : x.X.log (send x (q.bind k)) =
    x.X.log (send x q) ++ x.X.log (send x (k (x.X.output (send x q)))) := by
  rw [run]
  unfold send Sweep.Port.log Gate.send
  erw [events_substitute,events_substitute,events_substitute,events_bind]
  rfl

end Relay

variable {x : Fiber} {V : ℕ}

namespace State
variable (u : State x V)

theorem trace : x.X.log u.solve = u.emit ++ x.X.log u.next.solve := by
  obtain ⟨n,ρ,T,M,hf⟩ := u
  cases T with
  | root => rfl
  | step p h hd up =>
    let z := layer (x := x) p h M hf
    exact Relay.log x z.queries (Star.climb x.D.base (x.h.port.pull x.D.embed)
      x.relations x.rel_exact up (Row.parent_fixed p hf))

theorem value : x.X.output u.solve = x.X.output u.next.solve := by
  obtain ⟨n,ρ,T,M,hf⟩ := u
  cases T with
  | root => rfl
  | step p h hd up =>
    let z := layer (x := x) p h M hf
    exact Relay.output x z.queries (Star.climb x.D.base (x.h.port.pull x.D.embed)
      x.relations x.rel_exact up (Row.parent_fixed p hf))

end State

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
