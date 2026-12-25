module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryConjugate

@[expose] public section

/-! # Read the two expanded cyclic lists independently of solvability -/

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
theorem single (x : ∀ i, (b i).V) (hx : Word Γ (fun i => (b i).put (x i))) :
    Word Γ (fun i => matrix (coords (b i)) (expandRows
      (V := operators (b i)) (Coordinates.readBasis (b i).B.field).gens
      ((List.finRange (b i).B.n).map (rankOne (b i).B.space (x i))))) := by
  let c := fun i => (b i).B.field
  let v := fun i => (b i).B.space
  let B := fun i => unitsBasis (v i)
  let S := fun i => rankOne (v i) (x i)
  have read : ValueAccess c v Γ x := by
    intro β Δ e inc j hj
    exact TowerReduction.extract (fun i => v (e i)) (h.field.size.weaken inc)
      (fun i => x (e i)) (hx.weaken inc) j hj
  have r : PointBoard.Correction.Coefficients c B Γ S := digits c B h.field S (unitRows c v h.field h.n x read)
  apply (rowWord c B h.n (h.n.mul h.n) h.field.size S r).congr
  intro i
  dsimp only [coords,units,matrix,BasisRAM.axes,c,B,v]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,ExtensionRows.tower_tests]

open GI.RAM.Quartic.Elimination

theorem readList (x : ∀ i, (b i).V) (hx : Word Γ (fun i => (b i).put (x i))) :
    Word Γ (fun i => matrix (coords (b i)) (list (b i) (x i))) := by
  let l := fun i => (b i).orbit (x i)
  let n := fun i => (l i).length
  let f := fun i (v : (b i).V) => expandRows (V := operators (b i))
    (Coordinates.readBasis (b i).B.field).gens
    ((List.finRange (b i).B.n).map (rankOne (b i).B.space v))
  have w := h.cyclic x hx
  have hn := count (p := fun i => (b i).p) (V := fun i => (b i).V)
    (cs := fun i => (b i).tape.tests) (xs := l) w
  have r := all_rows (p := fun i => (b i).p) (V := fun i => (b i).V)
    (cs := fun i => (b i).tape.tests) (xs := l) h.scalar.width w
  have z := single (h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩)
    (fun j => (l j.1).get j.2) r
  apply (Inspect.collect (p := fun i => (b i).p) (V := fun i => operators (b i))
    (fun i => (BasisRAM.axes (coords (b i))).tests) l f hn z).congr
  intro i
  simp only [list,ProjectiveRight.endRows,expandRows,List.flatMap_assoc]
  rfl
end Conjugate
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
