module

public import Isomorphism.LogSquared.FrameRAM.AlignRead

@[expose] public section

/-! # All inputs to a single orbit comparison on a displayed batch -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead Support
open scoped _root_.Classical
variable (v : Node) (l : List v.v.P.I) (k : ℕ) (j : Fin (words l.length k).length)
local notation "K" => (v.cutGroup (v.batch l k j))

attribute [local instance] eqH coeffAlg coeffTower oppTower

def sheet : Sheet :=
  ⟨v,v.batch l k j,v.cutList l k j,v.cutList_eq l k j,
    v.alignmentReply l k j⟩

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)

include span in
theorem Entry.sheetRead (h : Entry Γ a l) (p : PointsRead Γ a ys)
    (large : ∀ i, (a i).z.M < (a i).v.active) (hj : Num Γ (fun i => (j i).val))
    (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Sheet.Read Γ (fun i => (a i).sheet (l i) (k i) (j i)) :=
  ⟨h.toData,c,(h.cutRows span j p large hj).1,h.alignWord span j p large hj c⟩

end Node

end GI.LogSquared.FrameRAM
end
