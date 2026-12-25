module

public import GIReduce.LogSquared.Coordinates.BlockChoice
public import GIReduce.LogSquared.Coordinates.RowDomain
public import GIReduce.LogSquared.Coordinates.PositionOrder

@[expose] public section

/-! # Transport the chosen charts and use the singleton table for letters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine GI.Vector.Source Equiv
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

def rowPick (i : R.Types c main O D) :
    ChartPick ((R.layout c main O D).locals i) (R.widthByType c main O D i)
      (Cutoff.threshold N.action.weight) p ((R.layout c main O D).letter i) := by
  cases i with
  | inl j =>
    let B := R.blockPick c main O (D.embed j)
    exact ⟨B.chart.rename (OrbitTable.equivalence D (R.Local c main O) j),
      B.heavy,fun h => by contradiction⟩
  | inr b =>
    apply tinyPick _ rfl (one_light _)
    change Subsingleton ↥(⊥ : Subgroup (OrbitTable.Base D (R.Local c main O)))
    infer_instance

def chosenAtlas (s : List R.group) (hs : listGroup s = R.limit c main O) :
    R.atlas c main O s hs where
  positionOrder := R.positionOrder c main O
  chart i := (R.rowPick c main O (R.scanBlocks c main O s hs) i).chart
  heavy i := (R.rowPick c main O (R.scanBlocks c main O s hs) i).heavy
  trivial i := (R.rowPick c main O (R.scanBlocks c main O s hs) i).trivial

end Row

end GI.LogSquared.Coordinates.Native
end
