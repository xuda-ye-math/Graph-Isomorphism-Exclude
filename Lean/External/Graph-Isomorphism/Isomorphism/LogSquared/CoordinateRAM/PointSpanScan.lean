module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanTails

@[expose] public section

/-! # Read the heavy-core transversal with the charged row budget -/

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

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

theorem coreTest (h : Names Γ x) :
    PrefixRead.RowScan.Test (fun i => (l i).batchAct) (fun i => (l i).coreGroup) Γ := by
  intro β Δ e inc g hg
  exact ((h.pull inc).quietRead (fun i => (g i).val) hg).congr fun i =>
    congrArg bit (propext ((l (e i)).core_iff (g i)))

theorem coreScan (h : Names Γ x) (p : Num Γ (fun i => rowCap (x i).u (r i)))
    (s : PermList Γ (fun i => (l i).coreInput.map (l i).batchAct)) :
    PermList Γ (fun i => (l i).coreTails.map (l i).batchAct) := by
  let _ : ∀ i, Finite (x i).D.lifted.ambient :=
    fun i => Finite.of_injective _ (x i).D.lifted.mixed_faithful
  let K := fun i => (l i).coreGroup
  let f := fun i => (l i).batchAct
  have t : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f :=
    PrefixRead.RowScan.matchesOfTest f h.total K (coreTest (l := l) h)
  apply Word.congr (Solvable.Selection.tails_word K f (fun i => (l i).coreInput)
    (fun i => (l i).coreMember) (fun i => core_test (x i).D (l i).k)
    h.total p s (fun i => (l i).core_bound) t)
  exact fun i => congrArg (Codec.permutation _).list.put
    (congrArg (List.map (f i)) (l i).core_order)

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
