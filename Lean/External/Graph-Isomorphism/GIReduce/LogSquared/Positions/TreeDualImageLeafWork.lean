module

public import GIReduce.LogSquared.Positions.TreeDualImageLeaves

@[expose] public section

/-!
# Total work of the solvable leaves over all nested requests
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
variable {p r W u m : ℕ} [Fact p.Prime] {α Z : Type}
    (l : Level p r W u Z α m)
    [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z] (hr : 0 < r) (K : PanelKit p)


def Level.leaves := (l.visited hr K).flatMap fun i => l.allSizes i hr K

def finalCharge (r W u m : ℕ) :=
  m^2 * 2^(65*u + endRate * (W + (terminalRadius r W)^2))

theorem Level.leaves_count : (l.leaves hr K).length ≤ finalCharge r W u m := by
  rw [Level.leaves,List.length_flatMap]
  refine (List.sum_le_sum (fun i _ => l.allSizes_bound i hr K)).trans ?_
  rw [List.sum_map_mul_right]
  exact Nat.mul_le_mul_right _ ((sum_squares _ _).trans
    (Nat.pow_le_pow_left (l.round.bound _) 2))

theorem Level.leaves_size (d : ℕ) (hd : d ∈ l.leaves hr K) : d ≤ m := by
  obtain ⟨i,hi,hg⟩ := List.mem_flatMap.mp hd
  exact (l.leaf_size i hr K d hg).trans ((List.le_sum_of_mem
    (List.mem_map_of_mem (f := l.round.dim) hi)).trans (l.round.bound _))

theorem Level.leaves_work :
    ((l.leaves hr K).map leafBound).sum ≤ finalCharge r W u m * leafBound m := by
  refine (List.sum_le_length_nsmul _ (leafBound m) ?_).trans ?_
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have h := l.leaves_size hr K d hd
    unfold leafBound
    gcongr
  rw [smul_eq_mul,List.length_map]
  exact Nat.mul_le_mul_right _ (l.leaves_count hr K)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

