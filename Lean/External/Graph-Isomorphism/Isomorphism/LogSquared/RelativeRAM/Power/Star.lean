module

public import Isomorphism.LogSquared.RelativeRAM.Power.Level

@[expose] public section

/-! # Realizing a listed star on a chosen pair of parent points -/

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
structure Stage extends Level where
  V : ℕ
  limit : Star.Limits (Wide.width x.X.d x.X.w) V p

namespace Stage
variable (v : Stage)
abbrev port := v.x.h.port.pull v.x.D.embed
variable (a b : Fin v.m)
abbrev query := Star.pair v.x.D.base v.port v.x.relations v.x.rel_exact v.p v.limit a
  v.fixed v.c b
abbrev program := Gate.send v.x.h.cap (v.query a b)

abbrev visit (g : v.x.H) : Visit :=
  ⟨v.x,v.n,v.m,v.ρ,v.σ,v.p,a,v.c,g,Star.list v.x.D.base v.p v.limit a,
    (Star.listed v.x.D.base v.p v.limit a).2,v.limit.width a,v.fixed⟩

theorem none (h : v.choice a b = Option.none) : v.program a b = .done Option.none := by
  unfold program query Star.pair
  rw [show transporter _ _ _ _ = _ from h]
  rfl

variable (y : v.x.Coset) (h : v.choice a b = some y)
include h

theorem found : v.program a b = (v.visit a y.rep).program := by
  unfold program query Star.pair
  rw [show transporter _ _ _ _ = _ from h]
  rfl

theorem output : (v.pair a b).output = true :: (v.visit a y.rep).raw.encode := by
  rw [Level.pair,output_wire,alignOutput,show transporter _ _ _ _ = _ from h]
  rfl

end Stage

structure KnownStage (Γ : Formula.Context α) (v : α → Stage) : Prop where
  data : Fields Γ (fun i => (v i).toLevel)
  cap : Num Γ (fun i => (v i).V)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
