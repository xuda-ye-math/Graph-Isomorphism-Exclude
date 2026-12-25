module

public import GIReduce.LogSquared.Positions.TreeDualImageTotal

@[expose] public section

/-!
# Count the solvable terminal calls separately from panel entries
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {α : Type} {r W u m : ℕ} {Z : Type} (l : Level p r W u Z α m) (i : l.round.index)

local notation "request" => l.round.task i
local notation "projection" => actual (childRead l.pieces (l.round.task i))


variable [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z] (hr : 0 < r) (K : PanelKit p)


def endRate := terminalRate smallRate + entryRate smallRate

def Level.leafSizes (g : (request).H) :=
  let x := Scan.branch request projection (l.enumerate i) g
  (l.finalFamily i hr).terminalList (l.finalJob i hr x) K (l.final_solvable i hr x)

def Level.allSizes := (l.calls i hr K).flatMap (l.leafSizes i hr K)

theorem Level.allSizes_bound :
    (l.allSizes i hr K).length ≤
      l.round.dim i ^ 2 * 2^(65*u + endRate * (W + (terminalRadius r W)^2)) := by
  let e := endRate * (W + (terminalRadius r W)^2)
  have h (g : (request).H) : (l.leafSizes i hr K g).length ≤ l.round.dim i ^ 2 * 2^e := by
    let x := Scan.branch request projection (l.enumerate i) g
    have hw : (l.finalFamily i hr).widthSum ≤ W :=
      (terminal_width l.B hr (l.passive_bound i)).le.trans (l.passive_bound i)
    exact ((l.finalFamily i hr).terminal_count (l.finalJob i hr x) K
      (l.final_solvable i hr x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _))))
  rw [Level.allSizes,List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (l.round.dim i ^ 2 * 2^e) ?_).trans ?_
  · intro x hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact h g
  rw [smul_eq_mul,List.length_map]
  refine (Nat.mul_le_mul_right _ (l.call_bound i hr K)).trans_eq ?_
  rw [mul_left_comm,pow_add]

theorem Level.leaf_size (d : ℕ) (hd : d ∈ l.allSizes i hr K) : d ≤ l.round.dim i := by
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hd
  let x := Scan.branch request projection (l.enumerate i) g
  exact (l.finalFamily i hr).terminal_size (l.finalJob i hr x) K (l.final_solvable i hr x) d hg

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

