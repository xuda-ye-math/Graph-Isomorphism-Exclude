module

public import Isomorphism.LogSquared.FrameRAM.CascadeCurrent

@[expose] public section

/-! # Issuing one batch in the original panel coordinates -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}

abbrev orders {r : α → Root} {a : α → Node} (j : ∀ i, Trail (r i).a (a i)) :=
  fun i => order (r i) (a i) (j i)

abbrev At (v : Node) (l : List v.v.P.I) (k : ℕ) := Fin (words l.length k).length

set_option maxHeartbeats 510000 in
theorem filterOne (main : CFSG) (f : α → Policy) (u : Prepared Γ r a j p)
    (large : ∀ i, (a i).z.M < (a i).v.active) (span : SpanRead Γ a (orders j) k)
    (y : ∀ i, At (a i) (orders j i) (k i)) (hy : Num Γ (fun i => (y i).val)) :
    Yield Γ f (Y := fun i => (a i).FilterRun ((a i).batch (orders j i) (k i) (y i)))
      (fun i z => (a i).output z.result.answer)
      (fun i z s => Paid (r i) s (charge (a i) ((a i).batch (orders j i) (k i) (y i))
        z.children)) := by
  let L := fun i => (j i).restrictLedger (r i).L (p i)
  let b := fun i => (a i).sheet (orders j i) (k i) (y i)
  have h : Entry Γ a (orders j) := u.localBase.entry
  have d : Sheet.Read Γ b := h.sheetRead span y u.localBase.points large hy u.ring
  have m : Mask Γ a (orders j) (fun i => (a i).batch (orders j i) (k i) (y i)) :=
    h.batchMask span y hy
  have z : Sheet.Board Γ b (orders j) (fun i => (L i).ys) := ⟨d,h,u.localBase.points,m⟩
  have bridge : Bridge Γ r b p := ⟨u.root,j,u.fits,u.indexed,m⟩
  have cap : Num Γ (fun i => (b i).costCap) := h.enumerationCap span y hy large
  have hi : ∀ i, (b i).K.index ≤ (b i).costCap := fun i =>
    (a i).cutIndex (orders j i) (k i) (y i)
  obtain ⟨s,w,e,g⟩ := boardRun (b := b) (l := orders j) (D := fun i => (L i).D)
    (p := p) (R := fun i => (L i).room) z u.localBase.cuts u.localBase.ready cap bridge
    (d.display (l := orders j) (D := fun i => (L i).D) u.localBase.read m u.scale) f main hi
  exact ⟨s,w,e,fun i => g i (w i).bounded⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
