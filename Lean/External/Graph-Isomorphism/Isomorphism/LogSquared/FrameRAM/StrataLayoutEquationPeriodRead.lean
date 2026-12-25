module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPeriods
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupIndex
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupEqual
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-! # Recover the silent part of the kernel with a bounded-index search -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}
variable (h : Read Γ d)
include h

theorem Read.stationary (g : ∀ i, (s i).G)
    (hg : Scan.Table Γ (fun i => (s i).old (g i))) :
    Num Γ (fun i => bit (g i ∈ (d i).ρ.left.ker)) := by
  have v : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have z := Session.equal (h.action v g hg) (BasisRAM.Map.identity h.base)
  exact z.congr fun i => congrArg bit (propext ((d i).stationary (g i)).symm)

set_option maxHeartbeats 550000 in
theorem Read.periods (a : ∀ i, (d i).Central) :
    ∃ l : ∀ i, List (s i).G, (∀ i, listGroup (l i) = (d i).periods) ∧
      PermList Γ (fun i => (l i).map (s i).old) := by
  let p := fun i => (s i).old.comp (s i).f.ker.subtype
  let z := fun i => asMembers (s i).f.ker (s i).rows (s i).exact_rows
  have wp : PermList Γ (fun i => (z i).map (p i)) :=
    Word.congr h.source.kernel (fun i => congrArg (Codec.permutation _).list.put
      (Session.members (s i).old _ _ (s i).exact_rows).symm)
  have t : RowScan.Test p (fun i => (d i).inner) Γ := by
    intro β Δ e inc g hg
    exact (h.pull inc).stationary (fun i => (g i).val) hg
  obtain ⟨L,hl,b⟩ := h.source.size
  obtain ⟨r,_,er,_,_,w,_⟩ := Session.enumerate (G := fun i => (s i).f.ker)
    (n := fun i => (s i).a.degree) p h.source.degree z
    (fun i => asMembers_generated _ _ (s i).exact_rows) wp (fun i => (d i).inner) t hl
    (fun i => ((d i).period_cost (a i)).trans (b i))
  refine ⟨fun i => (r i).map (s i).f.ker.subtype,?_,?_⟩
  · intro i
    rw [listGroup_map,er,(d i).periods_map]
  apply Word.congr w
  intro i
  exact congrArg (Codec.permutation _).list.put (List.map_map
    (l := r i) (f := (s i).f.ker.subtype) (g := (s i).old)).symm
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
