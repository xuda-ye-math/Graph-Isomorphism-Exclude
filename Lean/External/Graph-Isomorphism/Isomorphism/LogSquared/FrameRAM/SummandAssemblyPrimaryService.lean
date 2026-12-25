module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryConjugateLists
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryConjugateImages

@[expose] public section

/-! # Discharge primary descent using only the scalar terminal calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Conjugate
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower

attribute [local instance] module scalarTower
variable {x : α → Request}

theorem equation (k : Route.Read Γ (fun i => (x i).w))
    (t : Data Γ (fun i => (x i).before)) :
    Equation.Read Γ (fun i => linear (x i)) := by
  have z := base t
  refine ⟨input k t,z,Elimination.zero_row _ z.width,?_,?_⟩
  · intro β Δ e inc g hg
    exact image (t.pull inc) g hg
  intro β Δ e inc _ _
  exact Elimination.zero_row _ (z.width.weaken inc)

theorem rows (k : Route.Read Γ (fun i => (x i).w))
    (t : Data Γ (fun i => (x i).before)) :
    Rows.Read Γ (fun i => compare (x i)) :=
  ⟨equation k t,readList t _ t.left,readList t _ t.right⟩

end Conjugate

/-- All lifts are retained. The kernel need not act by scalars on the input. -/
theorem service : PrimaryService := by
  intro β Δ x k hp e t _
  have a := (Conjugate.rows k t).solve Rows.simple e hp
  obtain ⟨r,u,q⟩ := a
  exact ⟨r,u,fun i => (q i).trans (Conjugate.restore (x i))⟩
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
