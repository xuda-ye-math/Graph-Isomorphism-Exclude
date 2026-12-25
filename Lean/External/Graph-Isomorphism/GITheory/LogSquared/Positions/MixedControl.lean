module

public import GITheory.LogSquared.Positions.MixedDetection

@[expose] public section

/-!
# A faithful family of tests on individual fibers verifies all movement hypotheses
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open Named Movement Module GI.Position GI.Position.WreathAction
variable {G D X U : Type} [Group G] [Group U] [Fintype D] [Fintype X]
    (L : Named G D) (f : G →* Wreath U X) {s : ℕ}

namespace Fibers
variable {L f} (B : Fibers L f s)
include B

theorem support_le (H : Subgroup G) : support f H ≤ 2*L.movement H := by
  classical
  refine (Finset.card_le_card (B.covered H)).trans (Finset.card_biUnion_le.trans ?_)
  rw [movement,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ht := sparse (B.read H i) (B.seen H i) (fun _ hx => (Finset.mem_filter.mp hx).2)
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

variable [∀ i, Finite (L.E i)]

omit [Fintype D] in
theorem observe : L.Observed s := by
  intro i
  have : Finite (L.V i) := Module.finite_of_finite (L.E i)
  exact ⟨B.pure i,inferInstance,(points _ _ (B.stable i)).toPerm,B.small i,
    points_kernel _ _ (B.stable i) (B.total i)⟩

theorem control (hx : Fintype.card X ≤ 2^(s^2))
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^(s^2)) : Control L f s := by
  refine ⟨hx,hl,B.observe,fun i => ?_,fun H => (B.support_le H).trans
    (Nat.mul_le_mul_right _ (by decide))⟩
  have : Finite (L.V i) := Module.finite_of_finite (L.E i)
  exact (points_size _ (B.total i)).trans (B.small i)

end Fibers
end Mixed

end GI.LogSquared.Positions
end

