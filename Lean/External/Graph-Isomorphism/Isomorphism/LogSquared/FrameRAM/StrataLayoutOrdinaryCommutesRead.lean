module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCommutation
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupEqual

@[expose] public section

/-! # A displayed test for the commuting subgroup -/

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

theorem Read.commutes (r : Read Γ d) (h : ∀ i, (d i).Reduced) :
    RowScan.Test (fun i => (s i).old) (fun i => (d i).commuting (h i)) Γ := by
  intro β Δ e inc g hg
  let a := r.pull inc
  let l := fun i => (s (e i)).rows
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (s (e i)).old) a.src.kernel
  have hk := Atom.Probe.entries (l := l) (f := fun i => (s (e i)).old) a.src.kernel a.src.degree
  have view : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have u := (a.linear g hg).liftFin n
  have v := (a.pull view).linear (fun z => (l z.1).get z.2) hk
  have eq := Session.equal (v.thenMap u) (u.thenMap v)
  refine (BasisRAM.allFin (k := n) (P := fun i j =>
    ((d (e i)).matrixAt (g i)).comp ((d (e i)).matrixAt ((l i).get j)) =
    ((d (e i)).matrixAt ((l i).get j)).comp ((d (e i)).matrixAt (g i))) hn eq).congr ?_
  intro i
  exact congrArg bit (propext ((d (e i)).central_iff (h (e i)) (g i)).symm)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
