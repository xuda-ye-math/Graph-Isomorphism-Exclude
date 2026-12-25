module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupContinue
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCaseLine
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCaseTask

@[expose] public section

/-! # Compute the correction from displayed vectors and callback evaluations -/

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
namespace VectorCase
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {v : ∀ i, VectorCase (s i)}
variable (h : Read Γ v)
include h

variable (z : ∀ i, Option (GeneratorCoset (s i).G))
    (hz : ∀ i, answers (z i) = (v i).lines)

theorem Read.solve (hw : Word Γ (fun i => Solvable.reply (s i).old (z i))) :
    Word Γ (fun i => Solvable.reply (s i).old ((v i).task (z i) (hz i)).answer) := by
  let t := fun i => (v i).task (z i) (hz i)
  let _ : ∀ i, Module (ZMod (t i).p) (t i).V := fun i => (v i).d.prime
  let _ : ∀ i, IsScalarTower (ZMod (t i).p) (t i).F (t i).V := fun i => (v i).d.law
  have k := h.data.left.toRead
  suffices b : Affine.Correction.Visible Γ t (fun i => (t i).direct (BasisRAM.axes (v i).d.c)) from b.restore hw
  refine directVisible t (fun i => BasisRAM.axes (v i).d.c)
    h.data.src.degree k.scalars h.left ?_
  intro β Δ e a ha g hg
  have inc : Inclusion Γ Δ e := ⟨a,ha⟩
  exact ⟨h.data.move inc g (fun i => (v (e i)).x) hg (h.left.weaken inc),
    h.data.move inc g (fun i => (v (e i)).y) hg (h.right.weaken inc)⟩

theorem Read.exact (a : ∀ i, (v i).request.Scalar) :
    Session.Bill Γ s (fun i => (v i).d.n) (fun i => (v i).exactSet) := by
  refine (h.line a).next (n := fun _ => 0) ?_
  intro Ω inc c hc hw
  exact Session.Bill.free _ ((h.pull inc).solve c hc hw) (fun i => (v i).exact_reply (c i) (hc i))
end VectorCase
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
