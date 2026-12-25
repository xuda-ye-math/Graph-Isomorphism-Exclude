module

public import GIReduce.LogSquared.Positions.TreePassiveGap
public import GITheory.LogSquared.Positions.MixedKernel

@[expose] public section

/-!
# A solvable passive image removes the passive qualification from the gap
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

variable {Q : Type} [Group Q] (π : G →* Q) [Group.IsSolvable π.range]

omit [Fintype I] in
theorem perfect_silent (H : Subgroup G) [Group.IsPerfect H] : H ≤ π.ker := by
  rw [← Subgroup.map_eq_bot_iff]
  by_contra hn
  have _ : Group.IsPerfect (H.map π) := Group.IsPerfect.map π
  have _ : Nontrivial (H.map π) := (H.map π).nontrivial_iff_ne_bot.mpr hn
  exact Group.IsPerfect.not_isSolvable (H.map π)
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective (map_le_range π H)))

theorem absolute (h : Gap A π.ker t) : Gap A ⊤ t :=
  fun H hp _ => h H hp (perfect_silent π H)

omit [Group.IsSolvable π.range] in
theorem projected (h : Gap A ⊤ t) : A.Gap π (4*t+1) := by
  intro H hp hn
  exact h H hp le_top (fun he => hn (he.le.trans bot_le))

theorem kernel_solvable [Finite G] (h : Gap A ⊤ t) : Group.IsSolvable A.kernel := by
  let m := Nat.clog 2 (Nat.card A.kernel)
  have ht : Nat.card A.kernel ≤ 2^m := Nat.le_pow_clog (by decide) _
  have hp := Terminal.perfect A.kernel m ht
  have he : Terminal.last A.kernel m = ⊥ := by
    by_contra hn
    have hw := h _ hp le_top hn
    rw [A.in_kernel (Terminal.last_le A.kernel m)] at hw
    omega
  exact ⟨m,(map_eq_bot_iff_of_injective _ A.kernel.subtype_injective).mp he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

