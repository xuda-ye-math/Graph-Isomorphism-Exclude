module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Split

@[expose] public section

/-!
# Using the projected bases at the ordered label positions

This substitution can change the solving transcript of a fixed label.
The label count, generator permutations and kernel inclusion have the
same statements as before. No equality of transcripts is assumed.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

variable (s : List C.activeSlots) (hs : Listing s)

def basedData : C.Displayed (k := N.scalarDegree) :=
  { C.nativeData C.scalarBasis C.indexedLines s C.lineSlots hs C.lineSlots_spec with
    labels := C.columnBases }

abbrev indexedOrder :=
  rowOrder (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines
    C.lineKeys C.lineSlots C.lineSlots_spec

variable [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def basedTable := C.orderedTable hd main (C.basedData s hs) C.indexedOrder

theorem based_count : (C.basedTable s hs hd main).val.plan.chart.count = C.lineRows.length := rfl

omit [DecidableEq P] in
theorem label_cap : Fintype.card C.indexedFamily.I ≤ N.dimension ^ 132 := by
  apply C.indexedFamily.chart_limit
  rw [← Fintype.card_congr C.indexedLabel,Fintype.card_fin]
  exact C.lineRows_bound.trans_eq
    (congrArg (fun n => n ^ 4) (N.powerBase_dimension (N.commutant_field C.simple C.positive)))

def columnChart := (C.indexedFamily.chartOver C.label_cap).reordered C.indexedOrder

theorem based_chart :
    (C.basedTable s hs hd main).val.plan.chart = C.columnChart := rfl

theorem spectral_chart :
    (C.spectralTable s hs hd main).val.plan.chart = C.columnChart := rfl

theorem based_perm :
    (C.basedTable s hs hd main).val.plan.chart.labels.toPerm =
      C.columnChart.labels.toPerm := rfl

theorem spectral_perm :
    (C.spectralTable s hs hd main).val.plan.chart.labels.toPerm =
      C.columnChart.labels.toPerm := rfl

theorem based_image (i j : Fin C.lineRows.length) (g : N.G) :
    (C.basedTable s hs hd main).val.plan.chart.labels.toPerm g i = j ↔
      ∀ t : C.otherSlots, C.testLine t g⁻¹ (C.lineRows.get i t) (C.lineRows.get j t) = true := by
  have h := C.spectral_image s hs hd main i j g
  rw [C.spectral_perm] at h
  rw [C.based_perm]
  exact h

theorem based_matrix (x : N.VectorPair) (i j : Fin C.lineRows.length) :
    (C.basedTable s hs hd main).val.engine.matrix x i j =
      (C.displayedTable hd main (C.basedData s hs)).val.engine.matrix x
        (C.indexedOrder i) (C.indexedOrder j) :=
  C.orderedTable_matrix hd main (C.basedData s hs) C.indexedOrder x i j

end GI.Vector.Affine.Frame.Chief
