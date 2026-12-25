module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySection

@[expose] public section

/-! # Compute both induced actions over the original field -/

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

theorem Read.below : Read Γ (s := s) (fun i => (d i).below (u i) (h i)) := by
  refine ⟨r.src,k.restrict (k.meet r.left),k.restrict (k.meet r.right),?_⟩
  intro β Δ e inc g x hg hx
  have m := (k.pull inc).embed
  exact m.back (fun i => (u (e i)).injective) _
    (r.move inc g (fun i => (u (e i)).embed (x i)) hg (m.apply x hx))

theorem Read.above : Read Γ (s := s) (fun i => (d i).above (u i) (h i)) := by
  refine ⟨r.src,k.image r.left,k.image r.right,?_⟩
  intro β Δ e inc g x hg hx
  have m := k.pull inc
  have a := r.move inc g (fun i => (u (e i)).rep (x i)) hg (m.represent.apply x hx)
  apply (m.projection.apply _ a).congr
  intro i
  apply congrArg (u (e i)).up.put
  exact congrArg (( (d (e i)).above (u (e i)) (h (e i))).ρ.act (g i))
    ((u (e i)).sectionRight _)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
