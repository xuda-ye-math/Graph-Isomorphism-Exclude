module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSection
public import Isomorphism.LogSquared.FrameRAM.MovesFactor

@[expose] public section

/-! # Each nontrivial interval is a simple module before restriction to a returned coset -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} (d : Equation s) (j : ℕ) (c : GeneratorCoset s.G)

abbrev component : Submodule (ZMod s.p) (d.chief j).up.V := d.part j
abbrev rep : LinearRight (ZMod s.p) s.G (d.component j) := (d.chief j).up.ρ.subaction (d.component j) (d.part_stable j)

theorem simple : (d.rep j).Simple := by
  let R := (d.chief (j+1)).U
  let L := (d.chief j).U
  have atom (X : Submodule (ZMod s.p) d.V) (hx : ∀ g, ∀ v ∈ X, d.ρ.act g v ∈ X)
      (l : L ≤ X) (r : X ≤ R) : X = L ∨ X = R := by
    apply d.moves.interval j X _ l r
    apply (d.keeps_iff X).mpr
    intro g
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v,hv,rfl⟩
      exact hx g v hv
    intro x h
    exact ⟨_,hx g⁻¹ x h,d.ρ.vectors.inv_act x g⟩
  intro Y hy
  refine Moves.simpleFactor (F := ZMod s.p) (L := L) (R := R) (fun g v => d.ρ.act g v) (fun g v => (d.rep j).act g v)
    (d.le_next j) (d.component j).subtype (d.component j).subtype_injective
      (Submodule.range_subtype (d.component j)) ?_ atom Y ?_
  · intro g v x e
    exact (congrArg ((d.chief j).up.ρ.act g) e).trans ((d.chief j).project g x)
  exact fun g y h => hy g ⟨y,h,rfl⟩
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
