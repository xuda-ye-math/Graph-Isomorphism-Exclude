module

public import Isomorphism.LogSquared.FrameRAM.OrderedEnd

@[expose] public section

/-! # Identify the preserving algebra by homogeneous tests in orbit-row order -/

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
variable (b : Sheet)

abbrev preserved := preservingRows b.node.B.coeff b.node.B.space b.rs

theorem preserved_span : rowSpan b.node.F b.preserved =
    (preserving b.node.C b.U).toSubmodule :=
  preservingRows_span b.node.B.coeff b.node.B.space b.rs b.spans

abbrev lifted := internalRows b.preserved b.preserved_span
abbrev induced := inducedRows b.node.B.coeff b.node.B.space b.rs b.spans
abbrev restriction := (restrictHom b.node.C b.U).toLinearMap

abbrev checks := preservationTests b.node.B.space b.rs b.node.C
abbrev number (j : Fin b.checks.length) := Fin.cast
  (preservationTests_length (C := b.node.C) b.node.B.space b.rs) j

theorem check_apply (j : Fin b.checks.length) (u : b.node.C) :
    b.checks.get j u = b.node.B.space.repr
      (GI.FiniteAlgebra.reduceRows b.rs (Coordinates.fromBasis b.node.B.space).tests
        (op u • b.rs.get (b.number j).divNat)) (b.number j).modNat := by
  let R := GI.FiniteAlgebra.reduceRows b.rs (Coordinates.fromBasis b.node.B.space).tests
  let e := (GI.Position.Batches.Context.coeffAction b.node.F b.node.C b.node.V).toLinearMap.comp
    (opLinearEquiv b.node.F).toLinearMap
  let r := fun z : b.node.V × (b.node.V →ₗ[b.node.F] b.node.F) =>
    z.2.comp (R.comp ((LinearMap.applyₗ z.1).comp e))
  have h := LightRAM.RowCut.listPairs b.rs b.node.B.space.coord r
  have w := congrArg (fun l => l[j.val]?) h
  change b.checks[j.val]? = _ at w
  rw [List.getElem?_eq_getElem j.isLt,List.getElem?_map,List.getElem?_eq_getElem
    (show j.val < (List.finRange (b.rs.length * b.node.B.n)).length by rw [List.length_finRange]; exact (b.number j).isLt),
    List.getElem_finRange,Option.map_some,Option.some.injEq] at w
  rw [List.get_eq_getElem,w]
  rfl




end Sheet

end Node

end GI.LogSquared.FrameRAM
end
