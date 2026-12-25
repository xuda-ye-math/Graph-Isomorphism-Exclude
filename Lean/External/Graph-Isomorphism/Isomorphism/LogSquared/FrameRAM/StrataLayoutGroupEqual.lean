module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupCompact
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Stage

@[expose] public section

/-! # Compare prime matrices by their complete columns -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open Blocks.Sections
namespace Session
variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {x y : ∀ i, End (ZMod (p i)) (V i)}

theorem equal (a : BasisRAM.Map Γ b b x) (d : BasisRAM.Map Γ b b y) :
    Num Γ (fun i => bit (x i = y i)) := by
  apply (Affine.Principal.equal_num a.images d.images).congr
  intro i
  exact congrArg bit (propext ⟨Operators.Paths.columns_inj (b i) (b i) (x i) (y i),
    fun e => congrArg (fun u : End (ZMod (p i)) (V i) => BasisRAM.columns (b i) (b i) u) e⟩)
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
