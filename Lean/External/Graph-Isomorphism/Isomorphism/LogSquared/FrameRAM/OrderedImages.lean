module

public import Isomorphism.LogSquared.FrameRAM.OrderedAlgebra

@[expose] public section

/-! # Read both lists of cyclic generators from the one list of local operators -/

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
open GI.Position.Batches.Context.Corrections

variable {b : α → Sheet}

theorem Read.images (h : Read Γ b) (s : ∀ i, List (b i).group)
    (ht : Word Γ (fun i => Elimination.rows (b i).cols.tests ((b i).terms (s i))))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).node.put (v i).val)) :
    Word Γ (fun i => Elimination.rows (b i).subChart.tests ((b i).images (s i) (v i))) := by
  let z := fun i => (b i).terms (s i)
  let n := fun i => (z i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hn := Elimination.count (cs := fun i => (b i).cols.tests) (xs := z) ht
  have he := Elimination.all_rows (cs := fun i => (b i).cols.tests) (xs := z) h.columns ht
  have hx := h.contract v hv
  exact Elimination.map_rows (p := fun i => (b i).node.p)
    (V := fun i => (b i).U) (cs := fun i => (b i).subChart.tests)
    (l := z) (fun i => ⇑((b i).value (v i))) hn
    ((h.pull inc).eval (fun r => (z r.1).get r.2) he (fun r => v r.1) (hx.liftFin n))

abbrev origin (s : Sheet) : s.U := Batch.outsideSource s.R s.K s.node.left

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
