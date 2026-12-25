module

public import Isomorphism.LogSquared.InductionRAM.Input

@[expose] public section

/-! # A uniformly readable nonzero test vector independent of the queried pair -/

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

def sample : u.M.VectorPair where
  source := u.M.coords.elimBasis ⟨0,u.hn⟩
  target := u.M.coords.elimBasis ⟨0,u.hn⟩
  left := u.M.coords.elimBasis.ne_zero _
  right := u.M.coords.elimBasis.ne_zero _

theorem sample_read {v : α → Leaf j} (h : reading Γ v) :
    Word Γ (fun i => vector (v i) (sample (v i)).source) := by
  have e := GI.RAM.Quartic.Elimination.echelon (fun i => (v i).M.coords.tests)
    (fun i => (v i).M.coords.gens) h.data.prime h.data.width h.data.basis
  apply (GI.RAM.Quartic.Elimination.row_at
    (xs := fun i => GI.FiniteAlgebra.echelon (v i).M.coords.gens (v i).M.coords.tests)
    (cs := fun i => (v i).M.coords.tests) (i := fun i => ⟨0,(v i).hn⟩)
    h.data.width e (Num.const Γ 0)).congr
  intro i
  exact congrArg (vector (v i)) ((v i).M.coords.elimBasis_apply _).symm

def base := site main r u (sample (leaf main r u))

theorem base_read {v : α → Leaf j} (h : reading Γ v) :
    Site.Shown Γ (fun i => base main r (v i)) :=
  readable main r h (fun i => sample (leaf main r (v i))) (sample_read (inputs main r h))

end Survey
end GI.LogSquared.CentralRAM
end
