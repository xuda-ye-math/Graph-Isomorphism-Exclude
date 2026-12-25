module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsSolve
public import GIReduce.LogSquared.Positions.TreeCutColumns

@[expose] public section

/-! # Represent row spans by rectangular maps without any rank promise -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Double.Base

namespace Rows
section
variable {p t : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (l : List V)
def pad (j : Fin t) : V := if h : j.val < l.length then l.get ⟨j.val,h⟩ else 0

def rect (p t : ℕ) [Fact p.Prime] [Module (ZMod p) V] : (Fin t → ZMod p) →ₗ[ZMod p] V :=
  (Pi.basisFun (ZMod p) (Fin t)).constr (ZMod p) (pad l)

theorem rect_column (j : Fin t) :
    rect l p t (Pi.basisFun (ZMod p) (Fin t) j) = pad l j :=
  Basis.constr_basis _ _ _ _

theorem rect_range (h : l.length ≤ t) : (rect l p t).range = rowSpan (ZMod p) l := by
  rw [← Submodule.map_top,← (Pi.basisFun (ZMod p) (Fin t)).span_eq,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    rw [rect_column,pad]
    split
    · exact row_mem (List.get_mem _ _)
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ l from hx)
  let j : Fin t := ⟨i.val,i.isLt.trans_le h⟩
  apply Submodule.subset_span
  refine ⟨_,⟨j,rfl⟩,?_⟩
  rw [rect_column,pad,dite_eq_left (show j.val < l.length from i.isLt)]

end
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
