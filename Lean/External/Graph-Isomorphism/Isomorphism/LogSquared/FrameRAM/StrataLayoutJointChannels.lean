module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointProjections

@[expose] public section

/-! # Short lifts in either direction and projection of a complete answer -/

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
namespace Junction
open Node.Summand.Assembly GI.LogSquared.CoreRAM GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible GI.LogSquared.Wide.Wire

open GI.FiniteAlgebra.Dispatch

theorem recover (a : Junction) (z : Option (GeneratorCoset a.joint))
    (s : Set a.S) (hz : answers z = a.old ⁻¹' s) :
    answers (Result.shift a.old 1 z) = s := by
  rw [Result.shift_exact,hz]
  simpa only [mul_one] using Set.image_preimage_eq s a.ontoOld
namespace Read
variable {α : Type} {Γ : Formula.Context α} {b : α → Junction}
variable (h : Read Γ b)
include h

theorem toOld : Channel.Read Γ (fun i => (b i).exitOld) :=
  ⟨h.total,h.degree,h.basis,transform (X := fun i => ↥(b i).joint)
    (n := fun i => (b i).degree) (m := fun i => (b i).n)
    (fun i => (b i).basis.entries) (fun i => (b i).act) (fun i => (b i).earlier)
    h.total h.basis (fun k => (h.lift k).earlier)⟩

theorem toNext : Channel.Read Γ (fun i => (b i).exitNew) :=
  ⟨h.total,h.terms,h.basis,transform (X := fun i => ↥(b i).joint)
    (n := fun i => (b i).degree) (m := fun i => (b i).q.degree)
    (fun i => (b i).basis.entries) (fun i => (b i).act) (fun i => (b i).later)
    h.total h.basis (fun k => (h.lift k).later)⟩

theorem project (z : ∀ i, Option (GeneratorCoset (b i).joint))
    (hz : Word Γ (fun i => Solvable.reply (b i).act (z i))) :
    Word Γ (fun i => Solvable.reply (b i).action (Result.shift (b i).old 1 (z i))) := by
  let p := fun i => (b i).action
  have k := restrictReply (G := fun i => ↥(b i).joint) (n := fun i => (b i).n)
    (m := fun i => (b i).q.degree) (fun i => (b i).earlier)
    (fun i => (b i).act) (fun i => (b i).firstBlock) z h.degree h.terms hz
  exact sharedShift p (fun i => (b i).old) (fun _ => 1) z h.degree (neutralImage p h.degree) k

end Read
end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
