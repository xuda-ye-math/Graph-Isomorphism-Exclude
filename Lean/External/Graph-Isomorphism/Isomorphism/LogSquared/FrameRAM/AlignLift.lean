module

public import Isomorphism.LogSquared.FrameRAM.AlignInput

@[expose] public section

/-! # Use the identity correction exactly on the corrected kernel when prescribed -/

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
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical


namespace Sheet
variable {b : α → Sheet}

variable {l : ∀ i, List (b i).node.v.P.I} {ys : ∀ i, List (b i).node.Y}

theorem Read.lift (h : Read Γ b) (d : Entry Γ (fun i => (b i).node) l)
    (p : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (g : ∀ i, (b i).group) (hg : Scan.Table Γ (fun i => (b i).node.act (g i).val)) :
    Word Γ (fun i => BasisRAM.vector (b i).node.scalarBasis ((b i).lifts.coeff (g i)).val) := by
  have u := h.unit _ h.data.left (fun i => (g i).val) hg _
    (fun i => ((b i).carries (b i).node.left _ (g i).property.2).1)
  have t := d.cutBit (fun i => (b i).B) p mask (fun i => (g i).val) hg
  apply (Word.iteEq t (Num.const Γ 1) h.coeff.one u).congr
  intro i
  by_cases e : (g i).val ∈ (b i).K
  · rw [ite_eq_left (bit_true e),(b i).fixed _ e]
    rfl
  rw [ite_eq_right (mt (bit_eq _).mp e)]
  simp only [Sheet.lifts,ite_eq_right e]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
