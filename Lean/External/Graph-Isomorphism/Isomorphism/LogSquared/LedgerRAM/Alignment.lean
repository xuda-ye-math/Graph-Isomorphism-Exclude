module

public import Isomorphism.LogSquared.CentralRAM.Ready
public import GIReduce.Bound.LogSquared.Central.Batch

@[expose] public section

/-! # Equality of the iterative and the recursive restriction scans -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 5600
set_option maxHeartbeats 1500000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

/-- The iteration carries just the running restriction. The recursive account
also records the successful chief series and all the scans on the way. -/
theorem agree (m : ℕ) (C : u.M.Restriction) (hw : C.child.action.weight ≤ m) :
    let t := Central.Survey.descend main r m C.child C.simple C.positive hw
    (progress main r u)^[m] C = C.comp t.tally.result.val.last ∧ Settled t.series := by
  induction m generalizing C with
  | zero => exact ((C.child.action.weight_pos (C.child.commutant_field C.simple C.positive)).not_ge hw).elim
  | succ m ih =>
    dsimp only
    rw [Central.Survey.descend,Function.iterate_succ_apply]
    dsimp only
    split
    · rename_i A ha
      have st : interrupt main r (part u C) = some A := by
        unfold interrupt
        change interruptFor r (part u C) (Central.assemble C.simple C.positive main r).result = _
        rw [ha]
        rfl
      rw [progress,st]
      exact ih (C.comp A.toRestriction) (Nat.le_of_lt_succ ((A.weight_lt A.strict).trans_le hw))
    · rename_i B hb
      split
      · rename_i A ha
        have st : interrupt main r (part u C) = some A := by
          unfold interrupt
          change interruptFor r (part u C) (Central.assemble C.simple C.positive main r).result = _
          rw [hb]
          change (Central.Survey.inspect C.child C.simple C.positive).answer.getLeft? = _
          rw [ha]
          rfl
        rw [progress,st]
        exact ih (C.comp A.toRestriction) (Nat.le_of_lt_succ ((A.weight_lt A.strict).trans_le hw))
      · rename_i D hd
        have st : interrupt main r (part u C) = none := by
          unfold interrupt
          change interruptFor r (part u C) (Central.assemble C.simple C.positive main r).result = _
          rw [hb]
          change (Central.Survey.inspect C.child C.simple C.positive).answer.getLeft? = _
          rw [hd]
          rfl
        have same : progress main r u C = C := by rw [progress,st]
        rw [same,Function.iterate_fixed same]
        exact ⟨rfl,hd⟩

end Survey

end GI.LogSquared.CentralRAM
end
