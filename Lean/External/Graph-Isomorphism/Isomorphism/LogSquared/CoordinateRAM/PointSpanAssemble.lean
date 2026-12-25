module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanMerge
public import GIReduce.Vector.SingleExponential.Gather

@[expose] public section

/-! # The charged span merge in the original batch action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r} (l : Reached d)

abbrev batchDomain := (a.D.presentation d.layout a.s).domain.restrict l.Batch.subtype
  l.Batch.subtype_injective

abbrev memberBatch := GI.Sift.fastMember l.batchDomain.action l.batchDomain.points

theorem member_ok : MembershipSpec l.memberBatch :=
  GI.Sift.fastMember_correct l.batchDomain.action l.batchDomain.injective
    l.batchDomain.points l.batchDomain.complete

abbrev fromCore := Subgroup.inclusion (core_le a.D l.k)
abbrev coreAct := l.batchAct.comp l.fromCore

def assemble (ans : l.Batch → Option (GeneratorCoset (heavyCore a.D))) :=
  GI.Position.BudgetTest.shorten l.memberBatch (GeneratorCoset.merge
    (l.coreTails.map fun g => GI.FiniteAlgebra.Dispatch.Result.shift l.fromCore g (ans g)))

end Reached

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

theorem assembleRead (h : Names Γ x) (p : Num Γ (fun i => rowCap (x i).u (r i)))
    (s : PermList Γ (fun i => (l i).coreInput.map (l i).batchAct))
    (ans : ∀ i, (l i).Batch → Option (GeneratorCoset (heavyCore (x i).D)))
    (hr : SpanJoin.Reads (fun i => (l i).batchAct) (fun i => (l i).fromCore)
      (fun i => (l i).coreTails) ans Γ) :
    Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).assemble (ans i))) :=
  SpanJoin.combine (fun i => (l i).batchAct) (fun i => (l i).fromCore)
    (fun i => (l i).coreTails) ans
    (fun i => (x i).full_faithful.comp (l i).Batch.subtype_injective)
    h.total (coreScan (l := l) h p s) hr (fun i => (l i).coreInput)
    (fun i => batchList_top (x i).D (d i).layout (x i).s (l i).k)
    (fun i => (l i).memberBatch) (fun i => (l i).member_ok)

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
