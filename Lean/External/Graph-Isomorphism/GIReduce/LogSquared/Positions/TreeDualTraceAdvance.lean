module

public import GIReduce.LogSquared.Positions.TreeDualTraceChild

@[expose] public section

/-!
# Pass the dimension allowance to every requested child of an adaptive round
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
open Function Module GI.LogSquared.Models
variable {p r s W t : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : PanelKit p) (hr : highThreshold ≤ r) (ht : 64 * Named.orderRate ≤ t)
    (hs : s ≤ 2^r) (hW : W ≤ s*r)

variable {w u d : ℕ} {α : Type} (hw : w ≤ W)
    (l : Level p r w u Z α (levelLimit r w * d))

variable {k n : ℕ} (go : Down p r W (u/2) Z) (cost : DownCost p r W (u/2) Z)

def advanceCost (i : l.round.index) : ℕ := by
  classical
  let _ : ∀ o, Fintype (l.B o).G := fun _ => Fintype.ofFinite _
  let D := passiveDomain l.data
  let _ : Fintype (Supported l.B) := Fintype.ofFinite _
  exact childCost l.pieces t (l.slots_bound hr hs hW hw i) D.ρ.toPerm D.faithful
    (l.round.task i) l.data ((l.valid i).2.2.1.trans hw) (l.valid i).2.2.2.1 K hr ht go cost

theorem advanceCost_bound (hcap : u ≤ r*W) (hc : GoodCost t k n cost)
    (i : l.round.index) (hn : room r W k * l.round.dim i ≤ n) :
    advanceCost K hr ht hs hW hw l go cost i ≤
      (fund r W n + (k+1)) * (frameFactor r W t (k+1) u *
        (l.round.dim i ^ 2 * 2^(66*l.width))) := by
  classical
  let _ : ∀ o, Fintype (l.B o).G := fun _ => Fintype.ofFinite _
  let D := passiveDomain l.data
  let _ : Fintype (Supported l.B) := Fintype.ofFinite _
  exact childCost_bound l.pieces t (l.slots_bound hr hs hW hw i) D.ρ.toPerm D.faithful
    (l.round.task i) l.data ((l.valid i).2.2.1.trans hw) (l.valid i).2.2.2.1 K hr ht go cost hs hW hcap hc hn

omit [Fintype Z] [DecidableEq Z] in
include hr hw in
theorem Level.room_child (hn : room r W (k+1) * d ≤ n)
    (reply : ∀ i, l.round.answer i) (i : l.round.index) (hi : i ∈ l.round.program.requests reply) :
    room r W k * l.round.dim i ≤ n := by
  have hd := (List.le_sum_of_mem (List.mem_map_of_mem (f := l.round.dim) hi)).trans
    ((l.round.bound reply).trans (Nat.mul_le_mul_right _ (limit_le (large_positive hr) hw)))
  rw [room_step,Nat.mul_assoc] at hn
  exact (Nat.mul_le_mul_left _ hd).trans hn

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

