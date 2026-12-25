module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryConjugate

@[expose] public section

/-! # Charge the prime-field conjugation map for any supplied group element -/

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
variable {b : α → Node} (h : Data Γ b)
include h
theorem base : BasisRAM.Shown Γ (fun i => coords (b i)) :=
  ⟨h.field.prime,(h.n.mul h.n).mul h.field.size⟩

theorem image (k : ∀ i, (b i).H)
    (hk : Scan.Table Γ (fun i => (b i).act (k i))) :
    BasisRAM.Map Γ (fun i => coords (b i)) (fun i => coords (b i))
      (fun i => (move (b i)).act (k i)) := by
  let A := fun i => (b i).operator (k i)
  let c := fun i => (b i).B.field
  let v := fun i => (b i).B.space
  let B := fun i => unitsBasis (v i)
  have ad := readActions v h.field h.n A (h.forward k hk)
  have r : NativeEntries c B Γ (fun i j => (A i).conj (B i j)) :=
    conjugateRows c v h.field h.n A ad.1 ad.2
  have u := imageWord c B (h.n.mul h.n) h.field.size
    (fun i => (A i).conj.toLinearMap)
    (digits c B h.field (fun i j => (A i).conj (B i j)) r)
  refine ⟨base h,base h,u.congr ?_⟩
  intro i
  rw [columns_eq]
  dsimp only [coords,units,matrix,BasisRAM.axes,c,B,v]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,
    ExtensionRows.tower_tests]
  apply congrArg (Elimination.rows _)
  exact (congrArg (List.map (A i).conj.toLinearMap)
    (ExtensionRows.tower_rows (c i) (B i)).symm).trans List.map_map
end Conjugate
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
