module

public import GIReduce.LogSquared.Positions.TreeDualPanelLeaf

@[expose] public section

/-!
# Execute both boundary cases and every complementary restriction
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open FrameTree FrameTree.Levels
variable {p r u W : ℕ} [Fact p.Prime] {O Z Y : Type} [Fintype O] {z : Limits}
    {B : O → PassiveFactor p r} {v : Instance p Y z}


open GI.LogSquared.Models
/-- A call to the following level retains the local width in its query budget. -/
abbrev Down (p r W u : ℕ) [Fact p.Prime] (Z : Type) :=
  ∀ {w d : ℕ} {α : Type}, w ≤ W → 0 < d →
    Level p r w u Z α (levelLimit r w * d) → α

variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] (K : PanelKit p) (hr : highThreshold ≤ r)
    (ht : 64 * Named.orderRate ≤ z.t) (go : Down p r W (u / 2) Z)

omit [Fact p.Prime] [Fintype O] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] in
theorem large_positive (hr : highThreshold ≤ r) : 0 < r :=
  (three_rates (a := normalCost) (b := lettersCost) (c := scanCost) hr).1

def boundaries (a : FrameData v Z B W u) (hp : 0 < v.d) :
    Endpoints v (K.work v hp).1 where
  leaf _ g := (a.last K (large_positive hr) g).1.result
  gap _ j he := go a.sum hp (a.change j K hr ht (K.work v hp).1 (K.work v hp).2 he)

def frameInputs (B : O → PassiveFactor p r) [Fintype (Supported B)] (E : Envelope Y) : Inputs p Y z E where
  State x := FrameData x Z B W u
  setup x _ hp _ := (K.work x hp).1
  boundary _ _ hp a := boundaries K hr ht go a hp
  descend x _ hp a j _ _ _ := a.next (K.work x hp).1 j

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

