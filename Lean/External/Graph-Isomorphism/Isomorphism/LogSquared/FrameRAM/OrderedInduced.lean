module

public import Isomorphism.LogSquared.FrameRAM.OrderedPreserve
public import Isomorphism.LogSquared.FrameRAM.OrderedColumns

@[expose] public section

/-! # Restrict the preserving coefficients to the orbit span -/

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
namespace Read
variable {b : α → Sheet} (h : Read Γ b)
include h

theorem induceOne (u : ∀ i, preserving (b i).node.C (b i).U)
    (hu : Word Γ (fun i => (b i).node.scalarRow (u i).val)) :
    Word Γ (fun i => (b i).endRow ((b i).restriction (u i))) := by
  apply h.packAt
  intro β Δ e inc j hj
  have a := h.pull inc
  have w := a.expand _ (a.axis j hj)
  exact a.contract _ (a.data.actValue (fun i => (u (e i)).val)
    (fun i => ((b (e i)).subBasis (j i)).val) (hu.weaken inc) w)

theorem induced : Archive.Visible Γ (fun i => (b i).endRow) (fun i => (b i).induced) := by
  let m := fun i => (b i).lifted.length
  have v := h.lifted
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact Archive.map (fun i => (b i).lifted) (fun i => (b i).restriction)
    v.count ((h.pull inc).induceOne (fun z => (b z.1).lifted.get z.2) v.entries)

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end
