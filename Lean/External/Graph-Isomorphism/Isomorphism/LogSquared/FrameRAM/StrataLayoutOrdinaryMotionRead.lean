module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySquare

@[expose] public section

/-! # Read the entries of each transported action in the computed basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

theorem Read.entries (h : Read Γ d) (g : ∀ i, (s i).incl.range)
    (hg : Scan.Table Γ (fun i => (s i).action (g i))) (j l : ∀ i, Fin (d i).d.width)
    (hj : Num Γ (fun i => (j i).val)) (hl : Num Γ (fun i => (l i).val)) :
    Word Γ (fun i => BasisRAM.vector (d i).d.b ((d i).action.act (g i) (Pi.single (j i) 1) (l i))) := by
  have hm : Scan.Table Γ (fun i => (s i).old ((s i).back (g i))) := by
    apply Word.congr hg
    intro i
    exact congrArg (Codec.permutation (s i).a.degree).put ((s i).table (g i)).symm
  have v := h.left.toRead.basisVector (j := j) hj
  have k := h.move (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (s i).back (g i))
    (fun i => (d i).d.basis (j i)) hm v
  have z := h.left.toRead.coord (v := fun i =>
    (d i).ρ.act ((s i).back (g i)) ((d i).d.basis (j i))) k (j := l) hl
  apply Word.congr z
  intro i
  exact congrArg (fun y : Fin (d i).d.width → (d i).d.F => BasisRAM.vector (d i).d.b (y (l i)))
    (atColumn ((d i).ρ.comap (s i).back) (d i).d.basis (g i) (j i)).symm

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
