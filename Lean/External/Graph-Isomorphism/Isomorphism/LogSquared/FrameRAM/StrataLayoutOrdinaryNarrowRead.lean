module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryNarrow
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryOperatorSlice

@[expose] public section

/-! # Read the restricted equation directly from subspace generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}
variable {u : ∀ i, (d i).d.Flat}
    (r : Read Γ d) (k : Plane.Display Γ (d := fun i => (d i).d) u)
    (h : ∀ i, (d i).Stable (u i))
include r k

theorem Read.narrow (e : ∀ i, (d i).Fixed (u i)) :
    Equation.Split Γ (s := s) (d := fun i => ((d i).errorSpace (u i) (e i)).up)
      (fun i => (d i).narrow (u i) (h i) (e i)) := by
  have f := r.errorSpace k e
  have a := (r.left.join k).candidates k
  have b := k.candidates (k.meet r.left)
  have z := (BasisRAM.Map.identity f.data.base).slice _ b _ a
  exact ⟨f.up,f.projection.pushRows _ z⟩

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
