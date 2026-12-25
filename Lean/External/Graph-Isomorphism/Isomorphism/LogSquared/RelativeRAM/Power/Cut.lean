module

public import Isomorphism.LogSquared.RelativeRAM.Power.Nest

@[expose] public section

/-! # Holding the exact stabilizer and the ambient input at an outer trial -/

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
structure Cut where
  x : Fiber
  n : ℕ
  m : ℕ
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  a : Fin m
  M : Cells x.H n
  g : x.H
  inside : x.denote.ker ≤ σ.stabilizer a

namespace Cut
variable (c : Cut)
abbrev R := c.x.D.base
abbrev table := packet c.R c.ρ c.M
abbrev top := columns c.R c.σ
abbrev D := Scope.stabilizer c.R c.σ c.a
abbrev y := nested c.x c.σ c.a c.inside
abbrev keep := Star.keep c.R c.σ c.a
abbrev row := Fin c.n

variable (i j : c.row)
abbrev moved := c.ρ.act j c.g
abbrev adjusted := Fixed.shift c.g⁻¹ (c.M i (c.moved j))
abbrev meet := c.x.meet (c.adjusted i j) c.keep
abbrev slice := Star.slice c.R (port c.x) c.x.relations c.x.rel_exact c.ρ c.σ c.a c.M c.g i j
abbrev send := Relay.send c.x (c.slice i j)

theorem log : c.x.X.log (c.send i j) = c.x.X.log (c.meet i j) := by
  unfold send slice Star.slice
  rw [Relay.log]
  exact List.append_nil _

theorem result : c.x.X.output (c.send i j) = c.D.read (c.x.X.output (c.meet i j)) := by
  unfold send slice Star.slice
  rw [Relay.output]
  rfl

end Cut

structure CutData (Γ : Formula.Context α) (c : α → Cut) : Prop where
  phys : Physical Γ (fun i => (c i).x.X)
  coord : Coordinates Γ (fun i => (c i).x)
  table : Word Γ (fun i => (c i).table.encode)
  count : Num Γ (fun i => (c i).m)
  top : Scan.Batch Γ (fun i => (c i).top)
  point : Num Γ (fun i => (c i).a.val)
  shift : Scan.Table Γ (fun i => (c i).R.action (c i).g)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
