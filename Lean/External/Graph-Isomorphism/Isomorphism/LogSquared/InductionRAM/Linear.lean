module

public import Isomorphism.LogSquared.InductionRAM.Issued

@[expose] public section

/-! # A charged transport program for each irreducible linear leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 800000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Source GI.Position.Batches GI.Tables
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.LogSquared.DigitRAM GI.LogSquared.DigitRAM.Fiber
open GI.FiniteAlgebra.Transport
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (o : Origin u)
    (v w : u.M.V)

open GI.LogSquared.ProjectionRAM
abbrev level (j : ℕ) := max (Base.width (index j)) (Base.width (index j))
abbrev copies (j : ℕ) := (1*j*2+0)+0
abbrev overhead (j : ℕ) := (2*j*2+7)+7+1

theorem outerPrice : ModuleStep.Budget K (level j) (copies j) (overhead j)
    u.d u.N (calls main r u K cv pol o v w) := by
  have h : (Wide.Equations.pairs (last main r u).reps.length).length ≤
      LogSquaredBudget (1*j*2) (2*j*2) u.N u.d := by
    rw [Wide.Equations.pairs,List.length_product,List.length_finRange,← pow_two]
    exact LogSquaredBudget.power ((last main r u).bound.trans (Central.dimension u.h)) 2
  have b := ModuleStep.Budget.many _ (fun i : (last main r u).Row × (last main r u).Row =>
    (atRow main r u K cv pol o v w i.1 i.2).1) h
    (fun _ _ => cell_priced main r u K cv pol o _ _)
  exact b.append ((outerJob main r u K cv pol o v w).priced (k := index j) K le_rfl (degree u))

def linear (main : GI.CFSG) (r : ℕ) (K : Cyclic.Block) (cv : CoverFacts) (pol : PolarFacts) (f : Renders) : ModuleStep.Linear K j where
  l := level j
  a := copies j
  b := overhead j
  run u o v w :=
    (⟨(outerJob main r u K cv pol o v w).answer K,
      outerExact main r u K cv pol o v w,(calls main r u K cv pol o v w).length⟩,
      calls main r u K cv pol o v w)
  play _ oz h v w hv hw := outerPlayed main r K cv pol oz h f v w hv hw
  priced u o v w := outerPrice main r u K cv pol o v w

end Survey
end GI.LogSquared.CentralRAM
end
