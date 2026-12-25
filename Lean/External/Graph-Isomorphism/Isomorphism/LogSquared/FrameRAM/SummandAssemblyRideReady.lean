module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRideRead
public import Isomorphism.LogSquared.FrameRAM.RegularReady

@[expose] public section

/-! # Access the sizes and tests of a digitized target without any chosen enumeration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
attribute [local instance] jointDefect_normal
namespace Ride
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential
variable {r : α → Ride} (h : Route.Read Γ (fun i => (r i).w))

include h in
theorem weights (size : ∀ i j, (r i).w.panel.u j = Nat.clog 2 (Nat.card ((r i).w.panel.T j))) :
    Weights Γ (fun i => (r i).child) (fun i => (r i).w.order.sites.rows) :=
  (Numbered.portTests (fun i => (r i).child) (d := fun i => (r i).w.order)
    h.order).weights size

include h in
theorem equipped (z : Entry Γ (fun i => (r i).child) (fun i => (r i).w.order.sites.rows))
    {c : Numbered.ink (fun i => (r i).child) (fun i => (r i).w.order)}
    (tab : Numbered.Tables (fun i => (r i).child) Γ (fun i => (r i).w.order) c)
    (alg : Nonunit.Visible Γ (fun i => (r i).before.scalarBasis)) :
    Equipped Γ (fun i => (r i).child) :=
  Numbered.equipped (fun i => (r i).child) (fun i => (r i).solvable)
    (d := fun i => (r i).w.order) h.order z tab alg
end Ride
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
