module

public import Isomorphism.LogSquared.FrameRAM.GradeCorner
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Radical

@[expose] public section

/-! # Read the Jacobson radical on the side acting on the row space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

variable {b : Sheet} (x : b.Mark) (s : List b.group) (hs : listGroup s = locker x)

abbrev oppositeRing : Ring (corner x)ᵐᵒᵖ := MulOpposite.instRing
abbrev oppositeGroup : AddCommGroup (corner x)ᵐᵒᵖ := (oppositeRing x).toAddCommGroup
attribute [local instance] oppositeRing oppositeGroup
abbrev oppositeAlg : Algebra b.node.Z (corner x)ᵐᵒᵖ := inferInstance
attribute [local instance] oppositeAlg
abbrev opBasis := (cornerBasis x s hs).2.map (opLinearEquiv b.node.Z)

def jac := Radical.radicalBasis (Basis.singleton (Fin 1) b.node.Z) (opBasis x s hs)

theorem jac_span :
    rowSpan b.node.Z (jac x s hs) =
      (Ring.jacobson (corner x)ᵐᵒᵖ).restrictScalars b.node.Z :=
  (Radical.radicalBasis_correct (Basis.singleton (Fin 1) b.node.Z) (opBasis x s hs)).2.2

variable {b : α → Sheet} {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark}
    {t : ∀ i, (b i).group} {s : ∀ i, List (b i).group}

theorem Problem.opposite (h : Problem Γ w x t s) (d : Read Γ b) :
    Nonunit.Visible Γ (fun i => opBasis (x i) (s i) (h.exact i)) :=
  BasisRAM.opposite (h.algebra d)

theorem Problem.radical (h : Problem Γ w x t s) (d : Read Γ b) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (opBasis (x i) (s i)
      (h.exact i))).tests (jac (x i) (s i) (h.exact i))) :=
  UnitRAM.radical_basis (h.opposite d)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
