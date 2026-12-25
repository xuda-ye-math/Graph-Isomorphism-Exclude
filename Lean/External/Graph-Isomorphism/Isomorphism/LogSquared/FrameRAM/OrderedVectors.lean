module

public import Isomorphism.LogSquared.FrameRAM.OrderedSpace

@[expose] public section

/-! # Convert between the ambient and the intrinsic coordinates of each orbit span -/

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
attribute [local instance] subModule subTower
namespace Read
variable {b : α → Sheet} (h : Read Γ b)
include h

theorem sourceSpan : Word Γ (fun i => Elimination.rows (b i).node.tape.tests (b i).rs) :=
  h.data.spanRows _ h.gens _ h.data.left

theorem k : Num Γ (fun i => (b i).k) :=
  Elimination.count (cs := fun i => (b i).node.tape.tests) (xs := fun i => (b i).rs) h.sourceSpan

theorem size : Num Γ (fun i => (b i).k * (b i).node.B.e) := h.k.mul h.data.field.size

theorem width : Num Γ (fun i => (b i).subChart.tests.length) :=
  Nonunit.basis_width (fun i => (b i).subPrime) h.size

theorem basis : Word Γ (fun i => Elimination.rows (b i).subChart.tests (b i).subChart.gens) :=
  Nonunit.basis_rows (fun i => (b i).subPrime) h.data.field.prime h.size

theorem expanded : Word Γ (fun i => Elimination.rows (b i).node.tape.tests ((b i).subChart.gens.map (b i).inclusion)) :=
  (h.data.scalar.expand h.sourceSpan).congr fun i => congrArg (Elimination.rows (b i).node.tape.tests) (b i).expanded.symm

theorem ambientWidth : Num Γ (fun i => (b i).node.tape.tests.length) :=
  Nonunit.basis_width (fun i => ExtensionRows.tower (b i).node.B.field (b i).node.B.space)
    (h.data.n.mul h.data.field.size)

theorem expand (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).node.put (v i).val) :=
  Nonunit.push (fun i => (b i).inclusion) (fun i => (b i).node.tape) (fun i => (b i).subPrime)
    h.data.field.prime h.ambientWidth h.size h.expanded v hv

theorem contract (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).node.put (v i).val)) :
    Word Γ (fun i => (b i).row (v i)) :=
  Nonunit.pull (fun i => (b i).inclusion) (fun i => (b i).node.tape) (fun i => (b i).subPrime)
    h.data.field.prime h.ambientWidth h.size h.expanded
    (fun _ => Subtype.val_injective) v hv

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end
