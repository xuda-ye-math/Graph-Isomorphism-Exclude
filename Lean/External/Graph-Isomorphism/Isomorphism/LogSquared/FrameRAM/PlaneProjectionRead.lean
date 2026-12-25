module

public import Isomorphism.LogSquared.FrameRAM.PlaneProjection
public import Isomorphism.LogSquared.FrameRAM.PlaneOperatorMap
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryMatrixLift

@[expose] public section

/-! # Read a compatible projection in the smaller operator space -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.FiniteAlgebra.Dispatch GI.Service
open Summand.Assembly.Primary.Operators
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.project (k : Display Γ v) :
    Word Γ (fun i => BasisRAM.vector (d i).opRows ((u i).project (v i))) := by
  let l := fun i => (u i).rows ++ (v i).rows
  have hl := Elimination.append_rows h.rows k.rows
  have a := constraintMap h.base l _ hl h.rows
  have b := constraintMap h.base l _ hl k.rows
  have one : Word Γ (fun i => BasisRAM.vector (d i).raw
      (1 : End (ZMod (p i)) (d i).V)) :=
    (BasisRAM.Map.identity h.base).packed
  exact (h.toRead.inclusion.thenMap (Summand.Assembly.Primary.Operators.combine a b)).preimage _
    (LinearizationRAM.Product.pair (Elimination.zero_row _ a.source.width) (b.apply _ one))
end Plane

end Node

end GI.LogSquared.FrameRAM
end
