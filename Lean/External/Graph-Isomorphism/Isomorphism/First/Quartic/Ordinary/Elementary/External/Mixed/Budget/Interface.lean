module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Eligible

@[expose] public section

/-!
# The three-set rows of the budgeted kernel test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open GI.Position GI.Position.BudgetTest

namespace Batch

variable (b : Batch)

abbrev trimMap := trim b.x.N.A.action b.I
abbrev testMap := b.x.N.D.batchMap b.U b.trimMap
abbrev rowType := Row b.I
abbrev taskType := BudgetTest.Job b.I b.eligible
abbrev listed := b.x.N.R.listed b.I
abbrev rowList := BudgetTest.rows b.listed b.x.B.t
abbrev taskList := BudgetTest.jobs b.testMap b.listed b.x.B.t b.gs

def panel : Board where
  X := b.I
  d := ⟨b.listed,b.x.N.R.listed_distinct b.I,b.x.N.R.listed_complete b.I⟩

def rowWord (r : b.rowType) : Bits :=
  Replay.wrap (b.panel.code r.1) ++ Replay.wrap (b.panel.code r.2.1) ++ b.panel.code r.2.2

def taskWord (q : b.taskType) : Bits :=
  Replay.wrap (b.rowWord q.1) ++ (Codec.permutation _).put (b.perm q.2)

end Batch

/-- The exact rows, their left-coset representatives and the test used
both by the child algebra and by the later reply lookup. -/
structure Budget : Prop where
  rows : ∀ {α : Type} {Γ : Formula.Context α} {b : α → Batch}, Surface Γ b →
    Archive.Visible Γ (fun i => (b i).rowWord) (fun i => (b i).rowList)
  jobs : ∀ {α : Type} {Γ : Formula.Context α} {b : α → Batch}, Surface Γ b →
    PermList Γ (fun i => (b i).gs.map (b i).perm) →
    Archive.Visible Γ (fun i => (b i).taskWord) (fun i => (b i).taskList)
  accepts : ∀ {α : Type} {Γ : Formula.Context α} {b : α → Batch}, Surface Γ b →
    ∀ (r : ∀ i, (b i).rowType) (g : ∀ i, (b i).eligible),
      Word Γ (fun i => (b i).rowWord (r i)) → Scan.Table Γ (fun i => (b i).perm (g i)) →
      Num Γ (fun i => bit (BudgetTest.accepts (b i).testMap (r i) (g i) = true))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

