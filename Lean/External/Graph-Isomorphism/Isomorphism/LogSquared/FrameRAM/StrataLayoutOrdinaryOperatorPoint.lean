module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryOperatorRead

@[expose] public section

/-! # Read the target difference and every translated projection -/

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

theorem Read.point : Equation.Read Γ (s := s) (fun i => (d i).point (u i)) := by
  have p := r.left.toRead.opShown
  have x := r.left.project k
  have y := r.right.project k
  refine ⟨r.src,p,Elimination.sub_row p.prime y x,?_,?_⟩
  · intro β Δ e inc g hg
    exact (r.pull inc).conjugate g hg
  intro β Δ e inc g hg
  have t := x.weaken inc
  exact Elimination.sub_row (p.prime.weaken inc) (((r.pull inc).conjugate g hg).apply _ t) t

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
