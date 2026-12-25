module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLabels

@[expose] public section

/-! # Read and compress the independent product generators in heavy order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

theorem atPosition (t : CoverTests Γ x) (j : ∀ i, (x i).X)
    (hj : Num Γ (fun i => ((x i).numberAt (j i)).val)) :
    PermList Γ (fun i => atSite (x i) (j i)) := by
  let k := fun i => (x i).siteAt ((x i).numberAt (j i))
  apply Word.congr (RosterRead.singles t k hj)
  intro i
  have e : (x i).axis (k i) = j i := (Ordered.number (x i).places).symm_apply_apply _
  exact congrArg (fun z => (Codec.permutation _).list.put (atSite (x i) z)) e

theorem raw (h : Names Γ x) (t : CoverTests Γ x) :
    PermList Γ (fun i => (GI.LogSquared.Positions.Mixed.Chart.productGenerators (x i).D).map
      (action (x i))) := by
  let n := fun i => (heavyOrder (x i).D).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have z := atPosition (t.pull inc) (fun z => ((heavyOrder (x z.1).D).get z.2).val)
    h.heavyList.entries
  apply Word.congr (Atom.Probe.collect (l := fun i => heavyOrder (x i).D)
    (fun i j => atSite (x i) j.val) h.heavyList.count z)
  intro i
  exact congrArg (Codec.permutation _).list.put (labels (x i)).symm

theorem seed [∀ i, Fintype (x i).I] (h : Names Γ x) (t : CoverTests Γ x) :
    PermList Γ (fun i => (heavySeeds (x i).D).entries.map (action (x i))) := by
  apply Word.congr ((raw h t).compressed h.total)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (GI.LogSquared.Positions.Mixed.Chart.productDomain (x i).D)
      (action (x i)) (faithful (x i)) _).symm

theorem whole [∀ i, Fintype (x i).I] (h : Names Γ x) (t : CoverTests Γ x) :
    Word Γ (fun i => Solvable.reply (action (x i))
      (GI.Tables.Subset.whole (heavySeeds (x i).D).entries)) := by
  have e : Scan.Table Γ (fun i => action (x i) 1) :=
    Word.congr (Scan.Table.identity h.total) fun i =>
      congrArg (Codec.permutation _).put (map_one (action (x i))).symm
  exact (Word.bit Γ true).append (Word.append (seed h t) e)

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
