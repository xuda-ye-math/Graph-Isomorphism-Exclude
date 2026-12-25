module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryNarrowBound
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryNarrowRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFinish
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPass

@[expose] public section

/-! # Reduce fixed-endpoint comparison to a single affordable affine equation -/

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

variable (f : ∀ i, (d i).Fixed (u i))
theorem Read.slim : Equation.Read Γ (s := s) (fun i => (d i).slim (u i) (h i) (f i)) :=
  (r.narrow k h f).inside (fun i => (d i).contains (u i) (h i) (f i))

omit r k in
theorem pay (b : Session.Bill Γ s
    (fun i => 2*((d i).slim (u i) (h i) (f i)).n)
    (fun i => ((d i).slim (u i) (h i) (f i)).fibre)) :
    Session.Bill Γ s (fun i => 2*(d i).gap (u i)) (fun i => (d i).hit) :=
  (b.widen (fun i => Nat.mul_le_mul_left 2 ((d i).slim_bound (u i) (h i) (f i)))).change
    (fun i => (d i).exact_slim (u i) (h i) (f i))

include h f in
theorem Read.primary (hp : ∀ i, IsPGroup (s i).p (s i).f.ker) :
    Session.Bill Γ s (fun i => 2*(d i).gap (u i)) (fun i => (d i).hit) :=
  pay h f ((r.slim k h f).primary hp)

omit r k in
theorem residual (a : Equation.Service) : Residual := by
  intro β Δ v t b m z l e
  exact pay l e (a (m.slim z l e))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
