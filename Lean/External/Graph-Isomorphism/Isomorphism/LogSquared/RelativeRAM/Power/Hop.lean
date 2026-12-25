module

public import Isomorphism.LogSquared.RelativeRAM.Power.Copy

@[expose] public section

/-! # One route level independent of the pending matrix -/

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

structure Hop (x : Fiber) where
  l : ℕ
  n : ℕ
  m : ℕ
  k : ℕ
  α₀ : RightAction x.H (Fin l)
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  β : RightAction x.H (Fin k)
  q : Layer ρ α₀
  p : Layer ρ σ
  r : Layer σ β
  E : ℕ
  W : ℕ
  S : ∀ a, Star.Site (p.children a).action (Wide.width x.X.d x.X.w) E W
  fixed : x.denote.ker ≤ ρ.toPerm.ker

namespace Hop
variable {x : Fiber} (u : Hop x) (z : Cells x.H u.l)
abbrev burst : Burst := ⟨⟨x,u.n,u.m,u.ρ,u.σ,u.p,Star.leaves u.q z,u.fixed⟩,u.E,u.W,u.S,u.k,u.β,u.r⟩
abbrev blank := u.burst (fun _ _ => none)
abbrev fan := Star.fan x.D.base (port x) x.relations x.rel_exact u.q u.p u.r
  u.fixed u.S z
abbrev send := Relay.send x (u.fan z)
abbrev result := x.X.output (u.send z)

theorem same : u.send z = (u.burst z).send := rfl

theorem size : SmallCells x.s (u.result z) := by
  unfold result send
  rw [Relay.run]
  exact Star.fan_size x.D.base (port x) x.relations x.rel_exact u.q u.p u.r
    u.fixed u.S z _

theorem bound : u.k ≤ u.n := u.r.parent_count.trans u.p.parent_count

end Hop

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
