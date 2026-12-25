module

public import GIReduce.LogSquared.Positions.TreeDualTracePanel

@[expose] public section

/-!
# Pay the actual active group orders and cutoff in each child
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
open Module GI.LogSquared.Models FrameTree
variable {p r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] (b : ∀ i, Piece (T i) p r)
    (t : ℕ) (hc : Fintype.card I + 1 ≤ 2^(32*r))


open Function
variable {m : ℕ} [Fact p.Prime] {P Y α : Type} [Group P]
    (τ : P →* Equiv.Perm Y) (ht : Injective τ)
    (j : Cyclic (ZMod p) (nextGroup b P) m α)


variable {O Z : Type} [Fintype O] {B : O → PassiveFactor p r} (data : PassiveData P Z B)

local notation "V₀" => frameEntry b t hc τ ht j

variable {W u : ℕ} (hw : currentWidth b B ≤ W) (hu : (childNamed b j).squareCost ≤ u)
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] (K : PanelKit p) (hr : highThreshold ≤ r)
    (hs : 64 * Named.orderRate ≤ t) (go : Down p r W (u / 2) Z)

variable {s k n : ℕ} (cost : DownCost p r W (u/2) Z)

def childCost := panelCost (z := activeLimits b t) K hr hs go cost
  (initialData b t hc τ ht j data hw hu)

theorem childCost_bound (hb : s ≤ 2^r) (hW : W ≤ s*r) (hcap : u ≤ r*W)
    (hcst : GoodCost t k n cost) (hn : room r W k * m ≤ n) :
    childCost b t hc τ ht j data hw hu K hr hs go cost ≤
      (fund r W n + (k+1)) * (frameFactor r W t (k+1) u *
        (m^2 * 2^(66 * currentWidth b B))) := by
  have hfull := full_amount_le b
  rw [← child_square b j] at hfull
  have hcut : (activeLimits b t).M + 1 ≤ scanReserve r W t :=
    reserve_cut (large_positive hr) le_rfl hcap
      (hfull.trans (Nat.mul_le_mul_left _ hu)) le_rfl
  have harea := (frame_area b t hc τ ht j).trans (Nat.mul_le_mul_left _ hu)
  exact panelCost_bound (z := activeLimits b t) K hr hs go cost
    (initialData b t hc τ ht j data hw hu) hb hW hcst hn
    (frame_tuned b t hc τ ht j (large_positive hr)) harea hcut

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

