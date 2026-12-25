module

public import Isomorphism.LogSquared.FrameRAM.CoreSelect
public import Isomorphism.LogSquared.FrameRAM.Check

@[expose] public section

/-! # Decide source-stabilizer membership on any candidate subgroup -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Elimination
variable (v : Node) (J : Subgroup v.H)

abbrev keep := (v.v.q.task.action.subspaces.stabilizer
  (rowSpan v.F (v.orbit v.left))).comap J.subtype

theorem keep_iff (g : J) : g ∈ v.keep J ↔
    g.val ∈ mixedSet v.v.q.task.action v.C v.left v.left := by
  rw [mixedSet_eq _ v.B.coeff v.v.q.task.commutes]
  rfl

theorem keep_test (g : J) :
    rowSpan v.Z (ExtensionRows.expand v.B.field (v.orbit (v.operator g.val v.left))) =
      rowSpan v.Z (ExtensionRows.expand v.B.field (v.orbit v.left)) ↔ g ∈ v.keep J := by
  rw [ExtensionRows.expand_span,ExtensionRows.expand_span,Submodule.restrictScalars_inj,
    keep_iff]
  exact cyclicRows_iff v.B.coeff _ _

theorem Data.keeps (h : Data Γ a) (K : ∀ i, Subgroup (a i).H) :
    RowScan.Test (fun i => (a i).repr (K i)) (fun i => (a i).keep (K i)) Γ := by
  intro β Δ e inc g hg
  have d := h.pull inc
  have hx := h.move inc (fun i => (g i).val) _ hg d.left
  have hs := d.scalar
  have x := hs.expand (d.cyclic
    (fun i => (a (e i)).operator (g i).val (a (e i)).left) hx)
  have y := hs.expand (d.cyclic (fun i => (a (e i)).left) d.left)
  exact (equal_spans (fun i => (a (e i)).tape) _ _ d.field.prime hs.width x y).congr
    fun i => congrArg bit (propext (keep_test _ _ (g i)))

end Node

end GI.LogSquared.FrameRAM
end
