module

public import Isomorphism.LogSquared.RelativeRAM.Power.Follow

@[expose] public section

/-! # Static descriptions of the subset levels of a listed power -/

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

structure Diagram where
  x : Fiber
  n : ℕ
  k : ℕ
  ρ : RightAction x.H (Fin n)
  τ : RightAction x.H (Fin k)
  F : Star.Flags.Parts τ
  hk : 2^k ≤ n
  ht : (ρ.comap (F.part Finset.univ).subtype).Transitive
  E : ℕ
  W : ℕ
  S : F.Sites ρ (Wide.width x.X.d x.X.w) E W
  hf : x.denote.ker ≤ τ.toPerm.ker
  hr : x.denote.ker ≤ ρ.toPerm.ker

namespace Diagram
variable (v : Diagram)
abbrev V := (v.n+2)^3
abbrev nodes := v.F.nodes v.ρ
abbrev count (j : ℕ) := (v.nodes j).codes.length
abbrev atLevel (j : Fin v.k) : Hop v.x :=
  ⟨_,_,_,_,_,_,_,_,(v.F.down v.ρ j.isLt).layer,(v.F.middle v.ρ j.val).layer,
    (v.F.lift v.ρ j.val).layer,v.E,v.W,v.S j.val j.isLt,
    v.F.edge_kernel v.ρ j.val v.x.denote.ker v.hf v.hr⟩

abbrev suffix (h j : ℕ) (e : j+h = v.k) (z : Cells v.x.H (v.count j)) : Trail v.x v.V where
  X := Fin v.n
  E := v.E
  W := v.W
  l := v.count j
  h := h
  ρ := (v.nodes j).tableAction
  D := (v.nodes j).rows
  path := v.F.routeFrom v.ρ v.hk v.ht v.hf v.hr
    v.S h j e
  c := z

variable (c : Cells v.x.H v.n)
abbrev start := v.suffix v.k 0 (Nat.zero_add _) (Star.leaves (v.F.bottom v.ρ) c)
abbrev listed := v.F.listed v.ρ v.hk v.ht v.hf v.hr
  v.S v.x.D.base (port v.x) v.x.relations v.x.rel_exact c
abbrev send := Relay.send v.x (v.listed c)

theorem same : v.send c = (v.start c).solve := rfl

end Diagram

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
