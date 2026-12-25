module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryScalar
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCheck
public import Isomorphism.LogSquared.FrameRAM.PlaneGenerate
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionDirect
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionBranches
public import GIReduce.LogSquared.Positions.TreeCutAxis

@[expose] public section

/-! # A scalar kernel reduces vector transport to one displayed line -/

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
open GI.LogSquared.Coordinates GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Correction

structure VectorCase (s : Session) where
  d : Plane s.p
  ρ : LinearRight d.F s.G d.V
  x : d.V
  y : d.V

namespace VectorCase
variable {s : Session} (v : VectorCase s)
abbrev exactSet := LineCorrection.exactSet v.ρ v.x v.y
abbrev lines := LineCorrection.lines v.ρ v.x v.y
abbrev axis (x : v.d.V) := v.d.generate (rowSpan v.d.F [x]) [x] rfl
def request : Ordinary s :=
  ⟨v.d,Cut.projective (Cut.genuine v.ρ),v.axis v.x,v.axis v.y⟩

theorem correct : v.request.hit = v.lines := by
  ext g
  change v.ρ.subspaces.act (rowSpan v.d.F [v.x]) g = rowSpan v.d.F [v.y] ↔ _
  rw [Cut.move_axis,Cut.axis_span,Cut.axis_span,Submodule.span_singleton_eq_span_singleton]
  rfl

theorem bound : v.request.work ≤ v.d.n :=
  (Nat.mul_le_mul_right v.d.n (Cut.axis_rank v.d.F v.x)).trans (one_mul _).le

variable {α : Type}
structure Read (Γ : Formula.Context α) {s : α → Session} (v : ∀ i, VectorCase (s i)) : Prop where
  data : Ordinary.Read Γ (s := s) (fun i => (v i).request)
  left : Word Γ (fun i => (v i).d.put (v i).x)
  right : Word Γ (fun i => (v i).d.put (v i).y)

end VectorCase

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
