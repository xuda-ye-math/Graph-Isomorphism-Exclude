module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointChannels
public import Isomorphism.LogSquared.FrameRAM.CascadeDualResponse

@[expose] public section

/-! # Project the entire charged answer back to the source group -/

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
namespace Read
variable {α : Type} {Γ : Formula.Context α} {b : α → Junction}
variable (h : Read Γ b)
include h
open Node.Summand.Assembly GI.LogSquared.CoreRAM GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible GI.LogSquared.Wide.Wire

open GI.FiniteAlgebra.Dispatch

theorem respond {c : α → Control} {w m : α → ℕ} {f : α → Policy}
    (s : ∀ i, Set (b i).S) (u : Response Γ c w f m (fun i => (b i).act)
      (fun i => (b i).old ⁻¹' s i)) :
    Response Γ c w f m (fun i => (b i).action) s := by
  apply Paid.after u
  intro z
  let r := fun i => (z i).val
  let Ω := Γ.adjoin (fun i => Solvable.reply (b i).act (r i))
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  refine ⟨fun i => ⟨Result.shift (b i).old 1 (r i),
    (b i).recover (r i) (s i) (z i).property⟩,?_⟩
  exact (h.pull inc).project r (Word.input Ω none)

end Read
end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
