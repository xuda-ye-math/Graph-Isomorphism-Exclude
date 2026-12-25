module

public import GIReduce.LogSquared.Positions.TreePassiveModel
public import GIReduce.LogSquared.Positions.TreeTransfer

@[expose] public section

/-!
# An absolute frame length gives contraction with the actual classified models
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function
variable (H : Subgroup G) {Q J : Type} [Group Q] [Fintype J] {T : J → Type}
    [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : H →* ∀ i, T i) (q : H →* Q)
    (hp : Surjective p) {b : ℕ} (hs : Small b Q) (ht : ∀ i, 2^b < Nat.card (T i))
    (hn : q.ker ≤ N.subgroupOf H) (h : Gap A N t)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
include hp hs ht hn h main
variable {G' : Type} [Group G'] (B : Named G' J)
    [∀ j, Finite (B.E j)]
    (sz : ∀ j, GI.LogSquared.Models.Sizes (T j) (B.E j) (Module.finrank (B.E j) (B.V j)))

include sz

theorem shrink (hc : 64*Named.orderRate ≤ t) :
    2 * B.squareCost ≤ A.squareCost :=
  halves A N t H p q hp hs ht hn h main _ (square_budget B sz)
    (by omega)

theorem shrink_level (hc : 64*Named.orderRate ≤ t) {U j : ℕ}
    (hu : 2^j * A.squareCost ≤ U) :
    2^(j+1) * B.squareCost ≤ U := by
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ (shrink A N t H p q hp hs ht hn h main B sz hc)).trans hu

theorem shrink_mass (hc : 64*Named.orderRate ≤ t) {U j d : ℕ}
    (hu : 2^j * A.squareCost ≤ U) :
    2 * (d * B.squareCost) ≤ FrameTree.Levels.envelope (d*U) j := by
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left d (shrink A N t H p q hp hs ht hn h main B sz hc)).trans
    (FrameTree.Levels.dominates le_rfl hu)

end Passive

end Mixed
end GI.LogSquared.Positions
end

