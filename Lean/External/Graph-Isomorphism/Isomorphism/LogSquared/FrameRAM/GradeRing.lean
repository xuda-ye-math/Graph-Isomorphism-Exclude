module

public import Isomorphism.LogSquared.FrameRAM.GradeLaw

@[expose] public section

/-! # Exhibit the ambient endomorphism ring over the prime field -/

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

variable (b : Sheet)
abbrev slotAlg : Algebra b.node.Z (RowEnd b.node.F b.U) :=
  Algebra.compHom _ (algebraMap b.node.Z b.node.F)
attribute [local instance] slotAlg

abbrev matrixBasis := ExtensionRows.tower b.node.B.field b.slotBasis

variable {b : α → Sheet}
theorem Read.matrixRing (h : Read Γ b) :
    Nonunit.Visible Γ (fun i => (b i).matrixBasis) := by
  refine ⟨h.data.field.prime,(h.k.mul h.k).mul h.data.field.size,h.identityRow,?_⟩
  intro β Δ e inc x y hx hy
  exact (h.pull inc).multiply x y hx hy

theorem Read.expandedTerms (h : Read Γ b) (s : ∀ i, List (b i).group)
    (hs : Word Γ (fun i => Elimination.rows (b i).cols.tests ((b i).terms (s i)))) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests
      (ExtensionRows.expand (b i).node.B.field ((b i).terms (s i)))) :=
  (LightRAM.AlgebraRound.fieldSpace (fun i => (b i).slotBasis)
    h.data.field (h.k.mul h.k)).expand hs

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
