module

public import Isomorphism.LogSquared.FrameRAM.GradeMove
public import Isomorphism.LogSquared.FrameRAM.GradeScalar
public import Isomorphism.LogSquared.FrameRAM.GradeTarget
public import Isomorphism.LogSquared.FrameRAM.FactorLift

@[expose] public section

/-! # Read the algebra twist by inverting the chosen lift itself -/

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

attribute [local instance] oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower
  coreRing coreGroup

open GI.LogSquared.Positions GI.Service
attribute [local instance] finiteSpace Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {u : ∀ i, Numbering (x i)} {s : ∀ i, List (b i).group}
    {ys : ∀ i, List (b i).node.Y}

theorem Problem.twist (h : Problem Γ w x t s) (view : Projected Γ D w x t u)
    (board : Board Γ b l ys)
    (g : ∀ i, image (x i)) (hg : Scan.Table Γ (fun i => (u i).act (g i)))
    (v : ∀ i, (corner (x i))ᵐᵒᵖ)
    (hv : Word Γ (fun i => vector (opBasis (x i) (s i) (h.exact i)) (v i))) :
    Word Γ (fun i => vector (opBasis (x i) (s i) (h.exact i))
      (((u i).stageCover (D i) (w i)).twist (g i) (v i))) := by
  let gg := fun i => (((u i).lifts (D i) (w i)).pick (g i)).val
  let T := fun i => (b i).lifts.lift (gg i)
  let z := fun i => ((u i).stageCover (D i) (w i)).twist (g i) (v i)
  have d := board.toRead
  have a := h.map d
  have ht := board.motion gg (view.lift g hg)
  have hi := BasisRAM.inverse d.matrixRing T ht
  have hx := a.apply (fun i => (v i).unop) (hv.congr fun i => unopRow (h.exact i) (v i))
  have hy := d.matrixRing.mul (fun i => ((T i)⁻¹).val) (fun i => (v i).unop.val) hi hx
  have hr := d.matrixRing.mul _ (fun i => (T i).val) hy ht
  exact (a.back (fun _ => Subtype.val_injective) (fun i => (z i).unop) hr).congr
    fun i => (unopRow (h.exact i) (z i)).symm

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
